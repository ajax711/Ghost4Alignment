"""Forall-exists benchmarks from the KestRel/Elaenia suite (benchmarks/elaenia, 37 programs:
GNI from Unno et al., refinement examples, Antonopoulos et al. ForEx examples, Barthe et al.).

usage: python3 bench/run_elaenia.py <kestrel/benchmarks/elaenia> <out.jsonl> [--jobs 4]
"""
import argparse, json, os, re, sys, time, traceback, random, multiprocessing as mp
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))


def parse_header(src):
    m = re.search(r'/\*\s*@ELAENIA(.*?)\*/', src, re.S)
    body = re.sub(r'^\s*\*', ' ', m.group(1), flags=re.M)
    out = {}
    ia = body.find('aspecs:')
    ie = body.find('especs:')
    head = body[:min(x for x in (ia, ie, len(body)) if x >= 0)]
    out['aspecs'] = body[ia + 7:(ie if ie > ia else len(body))] if ia >= 0 else ''
    out['especs'] = body[ie + 7:(ia if ia > ie else len(body))] if ie >= 0 else ''
    keys = ['pre', 'forall', 'exists', 'post']
    for k in keys:
        # stop at the next `key:` of any name (some headers carry extra keys such as `pre_sketch:`)
        mm = re.search(r'(?<![\w.])' + k + r'\s*:(.*?)(?=^\s*\w+\s*:(?![:=])|\Z)', head, re.S | re.M)
        out[k] = mm.group(1).strip() if mm else ''
    for k in ('pre', 'post', 'forall', 'exists'):
        out[k] = ' '.join(out[k].split()).rstrip(';').strip()
    # the Barthe benchmarks name the two sides by function (`left.x`, `right.x`) instead of
    # `forall.x` / `exists.x`, and write array equality as `=a=`
    for k in ('pre', 'post'):
        for side in ('forall', 'exists'):
            fn = out.get(side)
            if fn and fn not in ('forall', 'exists') and out['forall'] != out['exists']:
                out[k] = re.sub(r'(?<![\w.])' + re.escape(fn) + r'\.(\w+)', side + r'.\1', out[k])
        out[k] = re.sub(r'(?<![\w.])left\.(\w+)', r'forall.\1', out[k])
        out[k] = re.sub(r'(?<![\w.])right\.(\w+)', r'exists.\1', out[k])
        out[k] = out[k].replace('=a=', '==')
    return out


def map_names(cond, where):
    if where == 'pre':
        cond = re.sub(r'\bforall\.(\w+)', r'in_l_\1', cond)
        cond = re.sub(r'\bexists\.(\w+)', r'in_r_\1', cond)
    else:
        cond = re.sub(r'\bforall\.(\w+)', r'l_\1', cond)
        cond = re.sub(r'\bexists\.(\w+)', r'r_\1', cond)
    return cond


def z3_repair(pyt, d, int_names, rng):
    """Return a copy of d that satisfies the precondition pyt (python syntax over in_l_/in_r_
    names), changing as few of the random int values as z3 lets us, or None.  Rejection sampling
    alone almost never hits preconditions such as `high == 0`, which left some benchmarks with only
    a handful of inputs and the invariant miner with hundreds of over-fitted candidates."""
    import ast
    import z3
    try:
        tree = ast.parse(pyt, mode='eval')
    except SyntaxError:
        return None
    env = {n: z3.Int(n) for n in int_names}

    def conv(e):
        if isinstance(e, ast.Expression):
            return conv(e.body)
        if isinstance(e, ast.BoolOp):
            xs = [conv(v) for v in e.values]
            return z3.And(*xs) if isinstance(e.op, ast.And) else z3.Or(*xs)
        if isinstance(e, ast.UnaryOp):
            v = conv(e.operand)
            if isinstance(e.op, ast.Not):
                return z3.Not(v)
            if isinstance(e.op, ast.USub):
                return -v
            return v
        if isinstance(e, ast.Compare):
            out, left = [], conv(e.left)
            for op, rc in zip(e.ops, e.comparators):
                right = conv(rc)
                out.append({ast.Eq: lambda a, b: a == b, ast.NotEq: lambda a, b: a != b,
                            ast.Lt: lambda a, b: a < b, ast.LtE: lambda a, b: a <= b,
                            ast.Gt: lambda a, b: a > b, ast.GtE: lambda a, b: a >= b}[type(op)](left, right))
                left = right
            return z3.And(*out) if len(out) > 1 else out[0]
        if isinstance(e, ast.BinOp):
            a, b = conv(e.left), conv(e.right)
            return {ast.Add: lambda: a + b, ast.Sub: lambda: a - b, ast.Mult: lambda: a * b}[type(e.op)]()
        if isinstance(e, ast.Name):
            if e.id in env:
                return env[e.id]
            if e.id in ('True', 'False'):
                return z3.BoolVal(e.id == 'True')
            raise KeyError(e.id)
        if isinstance(e, ast.Constant) and isinstance(e.value, (bool, int)):
            return z3.BoolVal(e.value) if isinstance(e.value, bool) else z3.IntVal(e.value)
        raise ValueError(ast.dump(e))
    try:
        f = conv(tree)
    except Exception:
        return None
    s = z3.Solver()
    s.set('timeout', 2000)
    s.add(f)
    names = list(int_names)
    rng.shuffle(names)
    for n in names:
        s.push()
        s.add(env[n] == d[n])
        if s.check() != z3.sat:
            s.pop()
    if s.check() != z3.sat:
        return None
    m = s.model()
    out = dict(d)
    for n in int_names:
        v = m.eval(env[n], model_completion=True)
        out[n] = v.as_long()
    return out


def work(args):
    path, budget = args
    from ghostweave.cfront import load_program, Unsupported
    from ghostweave.forall_exists import AEProblem, parse_specs, verify_ae, cond_to_py
    from ghostweave.driver import gen_inputs
    rec = {'bench': os.path.relpath(path, os.path.dirname(os.path.dirname(path)))}
    t0 = time.time()
    try:
        src = open(path).read()
        hd = parse_header(src)
        aspecs = parse_specs(hd['aspecs'])
        especs = parse_specs(hd['especs'])
        choice = set(aspecs) | set(especs)
        # the `_f` implementations are only for KestRel's test generation; drop them
        pA = load_program(src, hd['forall'], is_src=True, choice_funcs=choice)
        pE = load_program(src, hd['exists'], is_src=True, choice_funcs=choice)
        pre = map_names(hd['pre'] or 'true', 'pre')
        post = map_names(hd['post'], 'post')
        prob = AEProblem(pA, pE, pre, post, aspecs, especs)
        # inputs: honour equalities of the precondition, filter by its python reading
        eqs = re.findall(r'forall\.(\w+)\s*==\s*exists\.(\w+)', hd['pre'])
        pyt = cond_to_py(pre)
        rng = random.Random(7)
        inputs = []
        for _ in range(2000):
            d = {}
            for n, t in pA.func.params:
                d['in_l_' + n] = gen_inputs([(n, t)], 1, rng.randint(0, 10**9))[0][n]
            for n, t in pE.func.params:
                d['in_r_' + n] = gen_inputs([(n, t)], 1, rng.randint(0, 10**9))[0][n]
            for a, b in eqs:
                if 'in_l_' + a in d and 'in_r_' + b in d:
                    d['in_r_' + b] = d['in_l_' + a]
            if pyt is not None:
                try:
                    good = eval(pyt, {}, dict(d))
                except Exception:
                    good = False
                if not good:
                    ints = [n for n, v in d.items() if isinstance(v, int) and not isinstance(v, bool)]
                    d = z3_repair(pyt, d, ints, rng) if ints else None
                    if d is None:
                        continue
            inputs.append(d)
            if len(inputs) >= 30:
                break
        rec['n_inputs'] = len(inputs)
        verdict, info = verify_ae(prob, inputs, time_budget=budget)
        rec.update(verdict=verdict, plan=info.get('plan'), witness=info.get('witness'),
                   tried=info.get('tried'), dafny=info.get('dafny'), viable=info.get('viable'))
    except Unsupported as e:
        rec['verdict'] = 'unsupported'; rec['reason'] = str(e)
    except Exception as e:
        rec['verdict'] = 'crash'; rec['reason'] = type(e).__name__ + ': ' + str(e)[:300]
        rec['trace'] = traceback.format_exc()[-2000:]
    rec['time'] = round(time.time() - t0, 2)
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('root'); ap.add_argument('out')
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--budget', type=float, default=240)
    ap.add_argument('--filter', default='')
    a = ap.parse_args()
    todo = []
    for d, _, fs in sorted(os.walk(a.root)):
        for f in sorted(fs):
            if f.endswith('.c') and a.filter in os.path.join(d, f):
                todo.append((os.path.join(d, f), a.budget))
    with mp.Pool(a.jobs) as pool, open(a.out, 'w') as f:
        for rec in pool.imap_unordered(work, todo):
            f.write(json.dumps(rec) + '\n'); f.flush()
            print(f"{rec['bench']:42s} {rec['verdict']:12s} {rec['time']:7.1f}s {rec.get('plan') or rec.get('reason','')} {rec.get('witness') or ''}", flush=True)


if __name__ == '__main__':
    main()

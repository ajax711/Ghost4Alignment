"""Extract KestRel/Elaenia's own verdicts and times from the logs committed in the KestRel repo, for
side-by-side comparison with GhostWeave.

usage: python3 bench/kestrel_elaenia_logs.py <kestrel/results-elaenia> <out.jsonl>

The repo has two configurations:
  * `noalign-<bench>.log` (2025_07_07): KestRel's naive product, no alignment search.
  * `<bench>.log` (2025_07_03, 2025_07_05): alignment by loop counting, KestRel's full pipeline.
    When a benchmark appears on both dates the later log wins.
A log that ends without "Verified:" (or a benchmark with no log) counts as not verified.  KestRel's
experiment script uses a 5-minute timeout per benchmark.  Its times come from the authors' machine,
not ours, so compare orders of magnitude only.
"""
import json, os, re, sys

ALIASES = {'bubblesort': 'bubble-sort'}


def main():
    root, out = sys.argv[1], sys.argv[2]
    recs = {}
    for date in sorted(os.listdir(root)):
        for d, _, fs in sorted(os.walk(os.path.join(root, date))):
            for f in sorted(fs):
                if not f.endswith('.log'):
                    continue
                config = 'noalign' if f.startswith('noalign-') else 'aligned'
                stem = f[len('noalign-'):-4] if config == 'noalign' else f[:-4]
                bench = os.path.basename(d) + '/' + ALIASES.get(stem, stem) + '.c'
                text = open(os.path.join(d, f), errors='replace').read()
                ms = re.findall(r'Elaenia completed in (\d+)ms', text)
                ver = re.findall(r'Verified: (true|false)', text)
                recs[(bench, config)] = {
                    'bench': bench, 'config': config, 'date': date,
                    'verdict': 'proved' if ver and ver[-1] == 'true' else 'unknown',
                    'time': round(int(ms[-1]) / 1000, 2) if ms else None}
    with open(out, 'w') as fh:
        for k in sorted(recs):
            fh.write(json.dumps(recs[k]) + '\n')
    for cfg in ('noalign', 'aligned'):
        rs = [r for r in recs.values() if r['config'] == cfg]
        print(cfg, sum(r['verdict'] == 'proved' for r in rs), 'proved of', len(rs), 'logs')


if __name__ == '__main__':
    main()

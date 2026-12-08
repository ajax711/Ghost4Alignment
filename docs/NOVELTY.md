# How novel is GhostWeave?

This note answers one question: which parts of GhostWeave (relational verification by weaving P2
into P1 as ghost code, see [`README.md`](../README.md) and [`WRITEUP.md`](WRITEUP.md)) are new, and
which are known ideas in new packaging.  It complements [`LITERATURE.md`](LITERATURE.md), which
maps the field.  This note judges each of our claims against the closest prior work.

**Sources.**  Papers marked *(checked)* were checked against their abstract, landing page or full
text in December 2026.  Papers marked *(from memory)* are cited from well-known content and were not
re-read for this note.  A claim about what a paper does *not* do is weaker than a claim about what
it does: treat those as "we did not find it", not as proof of absence.

## Verdict in one paragraph

The core encoding is **not new as an idea**.  Running a second program as auxiliary code next to
the first is what a product program is, and "auxiliary code that can read but never change the
real program" is exactly ghost code.  Ghost monitors (Clochard, Marché, Paskevich, POPL'20) already
verify a target by running a ghost program alongside it.  The ∀∃ part (turn the ∃ side's
`assume`s into checked assertions, require the ∃ run to terminate) is very close to ForEx's
filter-adequacy transformation (Nagasamudram, Banerjee, Kanjamala, Naumann, 2025).  What looks
**new or at least unclaimed** is the combination: (1) soundness for *every* weaving comes from the
host verifier's ghost discipline plus one step lemma, so (2) the alignment search can be fully
automatic and untrusted, and (3) prophecy witnesses for ∀∃ are synthesized automatically and
checked by a stock verifier, which is the piece most worth turning into a paper.  The evaluation so
far (12/17 EqBench Eq pairs from one family, 4/5 Elaenia, 2 prophecy examples) is too small to
support a claim of being better than KestRel, Elaenia or ForEx.

## Claim-by-claim comparison

### Claim 1: "Relational verification without building a product program"

| Prior work | What it does | Relation to GhostWeave |
|---|---|---|
| Self-composition (Barthe, D'Argenio, Rezk, CSFW'04; Terauchi & Aiken, SAS'05) *(from memory)* | run P1 then P2 in one program | GhostWeave's `sequential` alignment *is* self-composition with P2 marked ghost |
| Product programs (Barthe, Crespo, Kunz, FM'11) *(from memory)* | interleave P1 and P2 into one program, verify it with a unary tool | a weaving is a product in which P2's half is ghost |
| Trends in relational verification (Beckert & Ulbrich 2018) *(checked)* | survey: relational logics, self-composition, products, coupling at synchronisation points, *weaving* of loops (Eilers et al.; Banerjee et al.), CHC-based coupling inference (Felsing et al.; Kiefer et al.) | uses the word "weaving" for the same loop interleaving; does not mention ghost code |
| Modular product programs (Eilers, Müller, Hitz, ESOP'18 / TOPLAS'20) *(checked: venue)* | products with activation flags, encoded in Viper | also reuses an unmodified unary verifier |
| Ghost monitors (Clochard, Marché, Paskevich, POPL'20) *(checked: abstract)* | an auxiliary *ghost* program monitors the target's execution; verifying the monitor proves the target correct | the closest "ghost program alongside the real one" idea.  Their monitors are hand-written in Why3 and target unary properties and infinite behaviours, not two-program relations or automatic alignment |
| Refinement with ghost abstract state (e.g. VCC "combined" approach, Divakaran et al., VSTTE'14) *(checked)* | abstract fields and abstract operation bodies placed next to concrete code, with a gluing invariant | the same pattern for ADT refinement, hand-written |
| The Spirit of Ghost Code (Filliâtre, Gondelman, Paskevich, CAV'14) *(from memory)* | formal erasure argument for ghost code | the soundness lemma GhostWeave relies on |

**Assessment.**  "No product program" is accurate only in the narrow sense that we do not define a
new product construction with its own soundness theorem.  The woven method is still a product
program, written in the host verifier's ghost sublanguage.  A reviewer will read it that way.  The
defensible claim is narrower and still useful:

> The host verifier's ghost discipline, plus the step lemma
> `if g1&&c {B}; …; if gn&&c {B}; while c {B} ≡ while c {B}`, makes **every** placement sound.
> No per-rule product soundness proof is needed, and the alignment can be chosen by an untrusted
> procedure.

We did not find a paper that states this "soundness for any placement" property for ghost
encodings.  It is close to folklore, though: Barthe et al.'s products are also sound by
construction, and their rule set already includes one-sided steps.  So this is a clean *framing*,
not a new theorem.

### Claim 2: "Alignment is placement, and placement is found automatically"

| Prior work | How alignment is chosen | Invariants |
|---|---|---|
| WhyRel (Nagasamudram, Banerjee, Naumann, TACAS'23 / STTT'25) *(from memory)* | user writes the biprogram | user |
| ForEx / WhyRel-E (Nagasamudram et al., arXiv:2509.04777, 2025) *(checked: full text)* | user writes the *bicom*; the paper notes "lockstep for similar syntax, otherwise left-first sequential" suffices for its benchmarks and calls search future work | user |
| KestRel (Dickerson, Mukherjee, Delaware, OOPSLA'25) *(checked)* | e-graph + equality saturation with algebraic realignment rules; extraction guided by execution traces | Daikon + Houdini, Dafny/SeaHorn back end |
| Churchill, Padon, Sharma, Aiken, PLDI'19 *(from memory)* | align concrete traces, then build the product | data-driven |
| Property-directed self-composition (Shemer, Gurfinkel, Shoham, Vizel, CAV'19) *(from memory)* | search compositions together with invariants | CHC/IC3 |
| Itzhaky, Shoham, Vizel, ESOP'24 *(checked: abstract)* | alignment is an uninterpreted predicate solved by a CHC solver; covers ∀\*∃\* | CHC solver |
| Chen, Wei, Feng, Bastani, Dillig, OOPSLA'19 *(from memory)* | RL policy over product rules | |

**Assessment.**  Trace-guided alignment search with Houdini and a Dafny back end is KestRel's
recipe.  GhostWeave's search space is different: placements with ghost scheduling state (counters,
"first iteration" flags, data-dependent ghost guards), not e-graph rewrites.  Ghost scheduling
state gives n:m, lagged and data-dependent alignments without new rewrite rules.  That is a real
difference, but an incremental one.  The paper would need a head-to-head comparison on KestRel's
`euf` suite (31 benchmarks) to claim more.  The current EqBench run covers only the CLEVER family
(17 Eq / 14 Neq).

### Claim 3: "∀∃ by ghost witnesses, ghost asserts and ghost termination"

| Prior work | Mechanism |
|---|---|
| Asymmetric product programs (Barthe, Crespo, Kunz, LFCS'13) *(from memory)* | products for ∀∃ in which the ∃ side's choices are resolved inside the product |
| RHLE / ORHLE (Dickerson, Ye, Delaware, ESOP'22) *(from memory)* | ∀∃ Hoare logic, ∃ choices described by specifications |
| ForEx (arXiv:2509.04777) *(checked: full text)* | the ∃ side's havoc-then-assume becomes a *filter*; the transformation adds `assert ∃x. Q` before each filter, and the result is checked as a ∀∀ product.  Bi-while takes a variant.  Witnesses are solver-found, except some ORHLE cases that needed a manual tactic.  No prophecy |
| PCSat / pfwCSP (Unno, Terauchi, Koskinen, CAV'21) *(from memory)* | Skolem functions for ∃ choices, synthesized as functional predicates in CHC solving |
| Itzhaky et al., ESOP'24 *(checked: abstract)* | witness function as an uninterpreted predicate in CHCs |
| Beutner & Finkbeiner, CAV'22 *(checked: abstract)* | ∀^k∃^l safety for software: strategy-based instantiation of ∃ plus a program reduction, in a fixed predicate abstraction |
| Hypra (Dardinier & Müller, PLDI'24 / OOPSLA'24) *(from memory)* | Hyper Hoare Logic in Viper; ∀∃ and beyond; user-annotated |
| Elaenia (KestRel's ∀∃ extension) *(from the artifact, see LITERATURE.md)* | 37 benchmarks; 19/37 in the committed "noalign" logs |

**Assessment.**  GhostWeave's ∀∃ encoding is ForEx's filter-adequacy idea expressed in ghost code.
Our "P2's `assume` becomes a ghost `assert`" plays the role of their `assert ∃x. Q`, with the
witness term supplied explicitly.  Our "Dafny proves the ghost loop terminates" plays the role of
their right-side variant.  The differences are that witnesses come from an enumerated term grammar
filtered by execution (not the solver), and that the alignment is found automatically.  Both are
engineering differences.  ForEx should be the main baseline for this part.

### Claim 4: "Prophecy witnesses, and weavings with no product counterpart"

| Prior work | Prophecy? |
|---|---|
| Abadi & Lamport, "The existence of refinement mappings" (1991) *(from memory)* | history and prophecy variables make refinement mappings complete; the origin of the idea |
| Beutner & Finkbeiner, "Prophecy variables for hyperproperty verification" (arXiv:2206.01797, CSF'22) *(checked)* | game-based ∀\*∃\* verification is incomplete; ω-regular prophecies make it complete (finite-state HyperLTL) |
| Beutner & Finkbeiner, "Hyperproperty verification, quantifier alternations, and games under partial information" (arXiv:2510.03942) *(checked)* | same idea for arbitrary alternation; prophecy variables are extra propositions set by ∀ players and checked by the formula |
| Jung et al., "The future is ours: prophecy variables in separation logic" (POPL'20) *(from memory)* | prophecy in Iris; interactive |
| ForEx *(checked)* | no prophecy |
| Nagasamudram & Naumann, alignment completeness (LMCS'25) | LITERATURE.md says the formalization supports prophecy at intermediate points; **not re-verified, check before citing** |

**Assessment.**  This is the most promising novelty.  We did not find an automatic,
program-level ∀∃ relational verifier that (a) synthesizes a prophecy witness, (b) resolves it with a
ghost check at exit (`(p == l_v) ==> ok`), and (c) is checked by an unmodified deductive verifier.
Beutner & Finkbeiner give the theory for why prophecy is needed (finite-state games), but their
software tool works inside a fixed predicate abstraction.  The `early-guess.c` / `early-flag.c`
ablation (proved with prophecy, unknown without) is the right kind of evidence.  It is currently
two hand-made examples and an ablation, not an impossibility result.

To make this a paper claim:

1. Prove the gap: exhibit a ∀∃ pair that no ForEx bicom (or asymmetric product) without prophecy
   can verify with invariants from a fixed language, and that a prophecy weaving can.  Beutner &
   Finkbeiner's incompleteness example is a template.
2. Run ForEx/WhyRel-E, Elaenia and the Itzhaky et al. CHC encoding on the two prophecy examples.  If
   one of them proves `early-guess.c`, the claim falls.
3. Find more natural instances than two crafted ones, for example from refinement of
   nondeterministic specs or from the ORHLE suite.

### Smaller claims

* **"Termination for free: if P1 terminates, P2 terminates with the same result."**  This is
  stronger than the partial equivalence most ∀∀ tools prove, but it is a known notion (total or
  full equivalence in regression verification).  ForEx also asks for a variant on the right.  Worth
  stating, not worth claiming as novel.
* **"Any untrusted proposer, LLM included, can choose the placement."**  True of every product
  construction whose rules are sound, and of KestRel's extraction.  The ghost framing makes it easy
  to explain, not unique.

## Recommended positioning

1. **Lead with** "fully automatic ∀∃ relational verification with prophecy witnesses, checked by a
   stock verifier", backed by a separation result (point 1 above) and a comparison with ForEx,
   Elaenia and the ESOP'24 CHC approach.
2. **Present the ghost encoding as the method, not the contribution.**  Cite ghost monitors,
   products, and ForEx as its ancestors, and claim the "any placement is sound" lemma as what makes
   untrusted search possible.
3. **Scale the ∀∀ evaluation** to all EqBench families that the frontend supports and to KestRel's
   `euf` suite before comparing numbers.
4. **Drop or soften** "without building a product program".  "Without a dedicated relational
   verifier" is accurate.

## References

* M. Abadi, L. Lamport. The existence of refinement mappings. TCS 82(2), 1991.
* G. Barthe, P. D'Argenio, T. Rezk. Secure information flow by self-composition. CSFW 2004.
* G. Barthe, J. M. Crespo, C. Kunz. Relational verification using product programs. FM 2011.
* G. Barthe, J. M. Crespo, C. Kunz. Beyond 2-safety: asymmetric product programs for relational
  program verification. LFCS 2013.
* B. Beckert, M. Ulbrich. Trends in relational program verification. In *Principled Software
  Development*, Springer 2018.
  [PDF](https://formal.kastel.kit.edu/biblio/researcher/ulbrich/pdf/BeckertUlbrich2018.pdf)
* R. Beutner, B. Finkbeiner. Prophecy variables for hyperproperty verification. CSF 2022.
  [arXiv:2206.01797](https://arxiv.org/abs/2206.01797)
* R. Beutner, B. Finkbeiner. Software verification of hyperproperties beyond k-safety. CAV 2022.
  [arXiv:2206.03381](https://arxiv.org/abs/2206.03381),
  [DOI](https://link.springer.com/10.1007/978-3-031-13185-1_17)
* R. Beutner, B. Finkbeiner. On hyperproperty verification, quantifier alternations, and games
  under partial information. [arXiv:2510.03942](https://arxiv.org/abs/2510.03942)
* J. Chen, J. Wei, Y. Feng, O. Bastani, I. Dillig. Relational verification using reinforcement
  learning. OOPSLA 2019.
* B. Churchill, O. Padon, R. Sharma, A. Aiken. Semantic program alignment for equivalence checking.
  PLDI 2019.
* M. Clochard, C. Marché, A. Paskevich. Deductive verification with ghost monitors. POPL 2020.
  [DOI 10.1145/3371070](https://doi.org/10.1145/3371070),
  [POPL page](https://popl20.sigplan.org/details/POPL-2020-Research-Papers/5/Deductive-Verification-with-Ghost-Monitors)
* T. Dardinier, P. Müller. Hyper Hoare logic. PLDI 2024.  T. Dardinier, A. Li, P. Müller. Hypra.
  OOPSLA 2024.
* R. Dickerson, Q. Ye, B. Delaware. RHLE: modular deductive verification of relational ∀∃
  properties. ESOP 2022.
* R. Dickerson, P. Mukherjee, B. Delaware. KestRel: relational verification using e-graphs for
  program alignment. OOPSLA 2025. [arXiv:2404.08106](https://arxiv.org/abs/2404.08106),
  [project page](https://www.cs.purdue.edu/homes/bendy/kestrel/index.html)
* P. Divakaran, D. D'Souza, N. Sridhar. Efficient refinement checking in VCC. VSTTE 2014.
  [PDF](https://www.csa.iisc.ac.in/~deepakd/papers/vstte-2014.pdf)
* M. Eilers, P. Müller, S. Hitz. Modular product programs. ESOP 2018; TOPLAS 2020.
  [PDF](https://pm.inf.ethz.ch/publications/EilersMuellerHitz19.pdf)
* J.-C. Filliâtre, L. Gondelman, A. Paskevich. The spirit of ghost code. CAV 2014.
  [PDF](http://tertium.org/papers/cav-14.pdf)
* S. Itzhaky, S. Shoham, Y. Vizel. Hyperproperty verification as CHC satisfiability. ESOP 2024.
  [arXiv:2304.12588](https://arxiv.org/pdf/2304.12588)
* R. Jung, R. Lepigre, G. Parthasarathy, M. Rapoport, A. Timany, D. Dreyer, B. Jacobs. The future
  is ours: prophecy variables in separation logic. POPL 2020.
* R. Nagasamudram, A. Banerjee, D. A. Naumann. WhyRel: an auto-active relational verifier. TACAS
  2023 (tool), STTT 2025.
* R. Nagasamudram, A. Banerjee, J. Kanjamala, D. A. Naumann. Forall-exists relational verification
  by filtering to forall-forall. 2025. [arXiv:2509.04777](https://arxiv.org/abs/2509.04777)
* R. Nagasamudram, D. A. Naumann. Alignment completeness for relational Hoare logics. LICS 2021 /
  LMCS 2025. [arXiv:2101.11730](https://arxiv.org/abs/2101.11730)
* R. Shemer, A. Gurfinkel, S. Shoham, Y. Vizel. Property directed self composition. CAV 2019.
* T. Terauchi, A. Aiken. Secure information flow as a safety problem. SAS 2005.
* H. Unno, T. Terauchi, E. Koskinen. Constraint-based relational verification. CAV 2021.

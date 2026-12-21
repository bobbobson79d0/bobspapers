# Binary RLSLPs and collage systems: verification sources

Anonymous verification supplement for binary grammar minimization.

## Check the proofs without Python

Requirements: Lean **4.36.0** (pinned in `lean-toolchain`), Bash and standard
Unix utilities. Only Lean's bundled libraries are used; Mathlib is not needed.
From this directory run:

```bash
bash check-main.sh
```

Lean is also located at `~/.elan/bin/lean` if it is absent from PATH.
For an existing terminal opened before elan was installed:

```bash
source "$HOME/.elan/env"
```

The script rebuilds **43 modules** in a fresh temporary directory with
warnings treated as errors. It scans every checked source for `sorry`,
`admit` and `sorryAx`, including comments. It prints `BinaryHardness.main_result`, its constituent statements and
**58 axiom reports**. Every report must use only `propext`, `Classical.choice`
and `Quot.sound`; missing reports or any failure cause a nonzero exit.
The main statement covers the formal reduction and certificate results supporting
Theorem 1.1.

Evidence is saved in `main-check/build.log`, `main-check/axioms.txt` and
`main-check/placeholders.txt`. Set `CHECK_LOG_DIR` to change this directory.

## Python alternatives and executable checks

```bash
python3 check-proofs.py
```

This independently rebuilds all 43 modules and audits the 58 axiom reports.
It saves `build.log` and `check-results.json`, including source hashes,
toolchain version and check time. The Bash checker does not invoke Python.

The separate collage implementation uses Python 3.10 or later:

```bash
python3 -B collage/check_round23.py --python-only > collage/python-results.json
```

This checks 2,044 small cases, 2,500 seeded mixed grammars, large hidden
powers, the interval-cut example, and four graph families with and without
shared hidden powers and cuts. `collage/reference-results.json` preserves
the exploration's complete expected output, including its eleven Lean
reports. The five non-Lean sections should match `collage/python-results.json`
exactly. Omitting `--python-only` also rebuilds the proof dependencies from
this flat archive; that output should match the entire reference JSON.
The executable checks supplement the proofs; they do not establish the
universal lower bound by enumeration. Large graph targets are checked by
lengths and marker positions, without materializing billions of bits.

## Read the theorem statements

Open `Together.lean` to see the four entry points imported in one environment.
For each theorem the statement precedes `:= by` in its defining file.

| Entry point | What it states |
| --- | --- |
| `Main.lean`: `BinaryRLSLP.main_reduction` | On one anchored binary RLSLP target, supplied-prime margin and exact length, all-budget cover equivalence, bounded witnesses and factor-73 error transfer. |
| `Decision.lean`: `Round23.reduction` | A binary collage target with a polynomial length bound, dictionary margin and cover/grammar equivalence for every budget, for a loop-free graph and a supplied prime `p >= 4(q+2)`. |
| `Approximation.lean`: `Round23.transfer` | Cross-multiplied factor-73 cover-error transfer for the collage target, assuming a sufficient dictionary margin, optimum lower bound, a cover of size at most `tau`, and incidence bounds. |
| `Witness.lean`: `Round23.witness` | For every nonempty binary target and budget `K`, collage feasibility iff a witness satisfies `s = min K (2D-1)`, `B = D+2s+3`, bounded powers, at most `s` rules and lengths at most `B^s`. |

The RLSLP approximation clause uses `p > 8(q+2)` and assumes `tau >= 1`,
`n <= 4*tau`, `m <= 3*tau`. The collage transfer takes the analogous
incidence conditions and `2*cost(Q) <= p*p`. The manuscript derives these
on isolate-free subcubic inputs and supplies prime search.

## Definitions and proof map

| Sources | Content |
| --- | --- |
| `Graph.lean` | `Round19.Graph`: nonempty edge list, distinct entries and valid endpoints. |
| `Projection.lean`, `Hom.lean` | RLSLP semantics and `Round20.BinarySmall`, charging terminals, joins and powers. |
| `Marker.lean`, `Sync.lean`, `Powers.lean` | Label recovery, binary synchronization and arbitrary power occurrences. |
| `BinaryProjection.lean` | Projection to an ordinary grammar with at most the input total rule count. |
| `Cuts.lean`, `Pieces.lean`, `Cover.lean` | Delimiter accounting, cube-freeness and ordinary-grammar cover bounds. |
| `Shared.lean`, `Hom.lean`, `BinaryReduction.lean` | Shared dictionary, RLSLP decision threshold and target length. |
| `Certificate.lean`, `Gap.lean`, `Main.lean` | RLSLP witness and approximation bounds, and their combined entry point. |
| `Bank.lean`, `Ranges.lean`, `Operations.lean`, `Scan.lean` | Gap obligations, end windows, local operations and `Round23.charge` on arbitrary intermediate strings. |
| `Edges.lean`, `Recovery.lean` | Injection of root obligations into simultaneous graph covers. |
| `Binary.lean` | Binary gap decoder; `Round23.DCC` and `Round23.Feasible`; binary cover recovery. |
| `Book.lean`, `Decision.lean` | Binary dictionary, upper bound and exact collage threshold. |
| `Thin.lean`, `Bounded.lean`, `Witness.lean` | Protected subsequences, simultaneous shortening, bounded collage feasibility. |
| `Together.lean` | Joint import, statement printing and axiom audit; no additional mathematical claim. |

In the RLSLP development tokens are `Option Bool`: `none` is an auxiliary
marker excluded from binary targets and witnesses. Collage bits are encoded
as `Option Unit`, with `none` the actual marker bit 1 and `some ()` the data
bit 0. Check `block` in `Binary.lean`: it has exactly one `none`. The two
representations have different meanings and are connected to the same
mathematical binary alphabet separately.

Collage `DCC` has literal and concatenation rules, powers of at least three,
and prefix/suffix cuts retaining at least two characters. `Round23.rep x k`
means **k+1 copies**: consequently the `DCC.pow` expression `rep x (k+2)`
means k+3 copies. `Program` in `Scan.lean` relaxes those numeric restrictions
for the lower bound. The certificate theorem uses the restricted `DCC`.
The formal environments store expansions and earlier membership references;
unused definitions and a root anywhere in the environment are permitted.
Choosing earlier indexed references, pruning and renumbering relate this
semantics to the paper's last-root convention.

## Verification boundary

Lean checks the core lemmas and reduction bounds. The following remain
written arguments or external inputs:

- Prime existence and polynomial search; input preprocessing and trivial cases.
- Correspondence with numbered grammar syntax and root conventions.
- Running times and bit complexity of construction, marker queries, cover
  extraction, certificate normalization and verification.
- The incidence bounds assumed by the formal approximation inequalities.
- The sharper concatenation-only RLSLP projection charge and the general
  distinct-pair cutting refinement.
- The ternary collage specialization and arbitrary-interval example.
- External Vertex Cover hardness, and assembly into polynomial-time and
  PTAS reductions. P, NP and PTAS reductions are not defined in this archive.

The one-sided proof permits hidden operands and arbitrary sharing. The
single-interval development has additional written obligations described
below. The papers treat the rule-count optimization problems.

## Source manifests

`source-manifest.json` preserves the 23 original proof sources;
`rlslp-v1-main-manifest.json` preserves the earlier entry-point/checker hashes.
`main-manifest.json` describes the current entry points/checkers, and
`collage-manifest.json` records the thirteen added proof modules copied
unchanged from round 23 plus integration hashes. `check-results.json`
records the actual checked source hashes. Namespace names are retained for
stable identification. The paths starting with `rounds/` are relative to the original project
root and document provenance. The archive builds independently.

## Single-interval cuts

`Ledger.lean` checks the bank and half-unit reservation, `Runs.lean`
checks run transitions, `Grammar.lean` checks charging for whole programs
and derives `Ledger39.grammarLower` under separated-occurrence premises,
and `Covers.lean` proves `Ledger39.recover` with target counts and label
ownership hypotheses. `Margins.lean` checks the threshold and transfer
arithmetic. The checkers compile all five modules after their local
dependencies. The paper supplies the concrete binary target and its
hypotheses, the upper witnesses and counterexample, the separate
factor-only argument, and the algorithmic and complexity proofs.

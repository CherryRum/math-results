# Source reconstruction for P-0117

Use Python 3.9 or later, a recent Git with partial clone support, curl and elan
on a Unix-like system. Run this from the directory containing `P0117.lean` and
`ReplayP0117.lean`. Choose a new directory with space for a full mathlib cache
and a large Lean build. The build downloads public source code and runs Lean
and Lake on it. Review the sources and use an isolated environment.

```sh
python3 deps/verify.py --work "$(mktemp -d)"
```

For the second-moment step alone, use a fresh work directory and run
`python3 deps/verify.py --h2 --work "$(mktemp -d)"`. This builds the same
dependencies and checks [H2.lean](../H2.lean). The script compares the H2
definition with the archived R2, then checks the conditional and applied
theorems separately. The [H2 log](../H2.verify.log) records the result.
The two targets share most of their dependencies, so their declaration
counts overlap.

To inspect the source set first, run the command with `--sources-only`. This
downloads, checks and stages the sources without running Lean. The separate
`--audit-only` mode builds all modules and checks both dependency closures,
skipping the additional replay in an empty kernel. Each run requires a fresh
directory. The script leaves the working directory intact for inspection.

The default command uses Lean 4.36.0 and the mathlib revision pinned in
[the project manifest](project/lake-manifest.json). It builds `Main`, compiles
the 200 modules in [the inventory](modules.json) in order, compiles
`P0117.lean` with warnings treated as errors, and runs `ReplayP0117.lean`.
The checker verifies the paths of the conditional and applied theorems
separately. The conditional theorem accepts RH as an argument. The applied
theorem uses the third-party declaration `riemannHypothesis` through
`LocalLegendre.RunNori.applied_cramer`. The checker permits only `propext`,
`Classical.choice` and `Quot.sound` as axioms, then replays the reachable
declarations in an empty Lean kernel and compares them to the originals.
These checks establish properties of the formal statements. Questions of
mathematical priority and independent scholarly review remain separate.

## Sources and credit

* [src](src/) contains 36 modules from Yulin Liu's local prime-gap work
  (`RunThyme`, `RunClove`, `RunTulsi`, `RunNori`). The last file,
  [RunNoriApplied.lean](src/RunNoriApplied.lean), connects the second-moment
  estimate to a supplied proof of RH.
* [Meng Tong and collaborators, Lean companions to mathematics papers](https://github.com/Tom-MengTong/lean-math-papers/tree/2b3a351b6d48d919680f0fc2f6d2edf83fdf921c/papers/prime-gaps-07998)
  supplies 105 modules under `PrimeGaps07998` and three integration files,
  `Gamma`, `Digamma` and `WeilUnderRH`. The upstream guide acknowledges
  OpenAI Codex. This build uses the integration lemma accepting RH and
  supplies its own choice of upstream proof below. No separate license file
  was located in that snapshot. Its Lean files are fetched directly from
  upstream and excluded from this distribution. No license to redistribute
  that source is implied.
* [Zeta23](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23)
  supplies 56 analysis modules. Its guide credits Levent Alpöge and Ralph
  Furman for the mathematics and Claude for the formalization. Copyright
  2026 Anthropic, PBC. See [Zeta23 NOTICE](licenses/Zeta23-NOTICE) for
  PrimeNumberTheoremAnd and mathlib credits.
* [The GRH adaptation in goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/612ea94b64c1acaa55b4b4597ef4699a65b6a1f6/lean/Migrated/lsernau/grh-lean/grh_show_term)
  supplies `Main`. This is the migrated readable edition under
  `Migrated/lsernau/grh-lean`. Its guide credits Levent Alpöge with Claude,
  and Claude for the Lean text. Copyright 2026 Anthropic, PBC. See
  [GRH NOTICE](licenses/GRH-NOTICE) and the
  [mathlib attribution](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/612ea94b64c1acaa55b4b4597ef4699a65b6a1f6/lean/Migrated/lsernau/grh-lean/grh_show_term/ATTRIBUTION.md).
  The Lake configuration is reduced from the goldbach-proofs Lean project
  with the package name and source path adjusted for this directory.

The GRH and Zeta23 distributions carry the [Apache 2.0 license](licenses/Apache-2.0.txt).
Their original notices are preserved here. Mathlib and its dependencies
are retrieved by Lake under their respective upstream licenses.

## Integrity and local modifications

Each inventory entry holds the SHA-256 of the original UTF-8 source file,
followed by the final SHA-256 when edited. The GRH tree has a separate
SHA-256 in [verify.py](verify.py), computed over its 803 Lean sources sorted
by relative path, using path, NUL, contents, NUL for each file. The script
checks both the SHA-256 and the full commit identifier of the Tong archive.

[edits.json](edits.json) records the Lean 4.36 compatibility changes to six
PrimeGaps07998 and thirteen Zeta23 modules. Each triple replaces a half-open
range of Unicode character offsets with new text. The edits run in reverse
order on a separate staging copy, leaving the downloaded originals intact.
The changes include tactic and library updates and dropping an unused suffix
of `Zeta23/FromPNTPlus/ZetaBounds.lean`. No precompiled proof objects are
included here. The code checks each resulting source against its recorded
hash before building.

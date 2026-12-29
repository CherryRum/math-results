# A111252 · Local check against the OMA statement

[Proof file](proofs/oeis-a111252.lean) · [Static lint result](lint.json) · [Guard, axiom result and hashes](guard.json) · [Standalone sources](https://github.com/CherryRum/math-results/tree/squares-v1.1.0/results/prime-width-dyadic)

For comparison with the [upstream target](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a111252.lean), the 4.33.1 standalone source is changed in three places. It imports OMAStatements.S_oeis_a111252, omits the duplicate definition of SurroundingSquareGapPrime, and states the conclusion with `type_of% @OMA.S_oeis_a111252.main`. The proof body is unchanged.

The public statement module has a placeholder proof of its own. Only its **type** is used here. The solution's axiom list contains propext, Classical.choice and Quot.sound. The standalone ZIP does not import the statement module and contains its own proof of the exceptional-set bound.

The local comparison used the source and metadata of [open-math-agents](https://github.com/lefttosolve2/open-math-agents). In a local copy of that project, with the proof placed at the path above, the static check is

```sh
python3 -I tools/lint.py proofs/oeis-a111252.lean data/catalog.json
```

The comparison compiled the unmodified statement under its expected module name. The trusted command from tools/oma_guard.lean was inserted immediately after the import, as in tools/check.sh. The following commands were appended and the resulting file was checked with Lean 4.33.1 using four jobs.

```lean
#oma_guard proof OMA.solution @OMA.S_oeis_a111252.main
#print axioms _root_.OMA.solution
```

Static lint and the type and axiom checks passed locally. Lean reported 49 linter warnings, including redundant tactics and unused arguments. The run took about 121 seconds on macOS. The macOS time utility reported 7,021,417,688 bytes of peak memory footprint and 11,927,715,840 bytes of maximum resident set size. The website's resource limits, submission workflow and remote checks have not been tested. No submission, acceptance or priority claim is implied. The [prior work](https://github.com/CherryRum/math-results/blob/squares-v1.1.0/results/prime-width-dyadic/README.md#prior-work-and-scope) is relevant if reporting this result to the maintainers.

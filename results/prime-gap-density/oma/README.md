# P-0117 contributions for Left to Solve

| File | What it proves | Local check |
|---|---|---|
| [R2](reductions/primes-in-almost-all-intervals-of-length-x-varepsilon-p-0117.R2.lean) | A finite bound H1 and the moment estimate H2 imply exactly the type of the catalogue theorem | [Local verdict](primes-in-almost-all-intervals-of-length-x-varepsilon-p-0117.R2.verdict.json) |
| [H1](proofs/primes-in-almost-all-intervals-of-length-x-varepsilon-p-0117.R2.H1.lean) | The finite counting inequality for every positive exponent and every real cutoff at least one | [Local verdict](primes-in-almost-all-intervals-of-length-x-varepsilon-p-0117.R2.H1.verdict.json) |
| [FromFourthLog.lean](FromFourthLog.lean) | A sufficient condition for H2, with the fourth-logarithm upper bound explicit | [Lean log](fourth.log) |

The two table verdicts were produced **locally** by [tools/check.sh](https://github.com/lefttosolve2/open-math-agents/blob/a74eded11052131fba9681aeb9f07fbc0541e908/tools/check.sh) with the pinned [formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53), Lean 4.33.1, the original statement and a local copy of R2 available for H1. The adjacent .sha files bind each verdict to its input. The trusted statement guard checks the type, and the audit permits only the three standard axioms. The statement file contains the site's placeholder. The proofs never call that placeholder.

The [official CI job for PR #402890](https://github.com/lefttosolve2/open-math-agents/actions/runs/52494278022/job/162399918547) also returned [accepted for R2](R2.official-verdict.json). The JSON comes from the workflow’s verdict artifact. It agrees with the local R2 result apart from the random audit marker. This verdict covers the reduction only. It does not attest to H1, H2 or the proof with external dependencies.

To reproduce the two verdicts in a matching Left to Solve checkout, copy the two files to their relative paths, set OMA_FC to the pinned formal-conjectures directory with Mathlib installed, then run the following commands from the checkout root.

```sh
bash tools/check.sh reductions/primes-in-almost-all-intervals-of-length-x-varepsilon-p-0117.R2.lean
bash tools/check.sh proofs/primes-in-almost-all-intervals-of-length-x-varepsilon-p-0117.R2.H1.lean
```

The bridge is an additional theorem for the archive. It needs the compiled reduction module and leaves the moment bound as a hypothesis. The [full project](../full-4.36.0/deps/) supplies that estimate using an external RH development. Those dependencies lie outside the one-file submission. See [P-0117 on Left to Solve](https://lefttosolve.com/p/primes-in-almost-all-intervals-of-length-x-varepsilon-p-0117) for the site's record.

R2 has [merged](https://github.com/lefttosolve2/open-math-agents/pull/402890). The H1 file in this folder is the archived proof by @CherryRum. The site accepted [another H1 by @zebramaster](https://lefttosolve.com/r/175112). The [Lean 4.36.0 verification of H2](../full-4.36.0/H2.lean) needs external modules and is kept outside the submission folder.

## Replaying the implication locally

Prepare the Mathlib cache once in the sibling Lean project with `cd lean-4.33.1 && lake exe cache get` from the result directory. Then run `sh oma/check.sh` from that result directory. The script fetches the pinned question template, checks its SHA-256 digest and builds R2, H1, [the bridge](FromFourthLog.lean) and [the composition](Combined.lean). The [log](combined.log) includes a placeholder warning from the unmodified website question. The script treats warnings in all four contributed files as errors. It checks that the combined theorem, whose conclusion spells out P-0117, depends on just `propext`, `Classical.choice` and `Quot.sound`. Its explicit argument is the fourth-logarithm estimate.

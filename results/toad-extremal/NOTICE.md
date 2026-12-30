# Sources and attribution

Yulin Liu, *Unavoidable sums and the primes between consecutive squares*, 30 December 2026.

The modules Extremal, Interval, Unavoidable, Stability and Andrica are new to this note. OpenAI Codex assisted in the derivation, formalization, testing and writing.

The eight modules listed in [core.txt](core.txt) are unmodified copies from [the Toad maxima release](https://github.com/CherryRum/math-results/tree/57aee9d6e1633609c63ddf52df693f26fbe9dff5/results/toad-maxima/proofs), originally in goldbach-local/tools/legendre-certificates at revision 6f452f76a4809d69158910dfd07ab6bbae001bcd. The current archive omits the analytic development and uses only those finite modules and the pinned Mathlib dependencies.

The compiler script and the replay driver adapt the corresponding files from the same Toad maxima release. The driver uses a new list of roots, goals and required declarations. It was derived from RunTulsiReplay.lean in the local development based on [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs). The upstream [Apache 2.0 license](LICENSE.goldbach-local) accompanies these materials.

The context and template criterion appear in Toad, [A sum-product type conjecture related to the gap of primes](https://hexagonmath.org/pdf/2612.05895v1#page=3), Lemma 2.4 and Proposition 2.5, Hexagon 2612.05895v1, 22 December 2026. The statements here establish equivalences and finite extremal results, with no priority claim.

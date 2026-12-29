# A seven-letter counterexample to a ratio inequality for double descents

**Yulin Liu** · [中文](README.zh-CN.md) · [Lean proof](proofs/Zhu.lean) · [Verification log](verification.log)

Number the positions of a permutation $w$ of $1,\ldots,n$ starting at 1. Position $i$ is a double descent if

$$
w_{i-1}>w_i>w_{i+1}.
$$

Write $d(n,i)$ for the number of permutations whose only double descent is at $i$. For example, $(3,2,1,4,5,6,7)$ contributes to $d(7,2)$.

## The comparison

For an even index $2\le i<\lceil n/2\rceil-1$, [Christopher Zhu, Conjecture 6.3](https://arxiv.org/pdf/1910.12818v2#page=13), predicts

$$
\frac{d(n,i)}{d(n,i+1)}>\frac{d(n,i+2)}{d(n,i+3)}.
$$

Take $n=7$. The upper endpoint is $\lceil7/2\rceil-1=3$, so $i=2$ is admissible. Counting all $7!=5{,}040$ permutations gives

$$
\begin{array}{c|rrrrr}
i&2&3&4&5&6\\\hline
d(7,i)&426&363&462&363&426
\end{array}
$$

Both denominators equal 363. The two numerators give the reverse inequality,

$$
\frac{426}{363}<\frac{462}{363}.
$$

This disproves the even branch as stated. [Yufeng Liu's preprint](https://aixiv.online/abs/2612.10947) identifies the same exception and discusses the remaining cases. This package verifies the counterexample alone.

## Verification

[Zhu.lean](proofs/Zhu.lean#L14) proves that the list enumerates every permutation exactly once. Lean evaluates the five counts by kernel reduction. The final theorems refute the cross-multiplied assertion and establish the reverse comparison over the rationals with positive denominators.

With Git, elan and Python 3.9 or later, run

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
python3 verify.py
```

Alternatively, use `python3 verify.py /absolute/path/to/project` with [the pinned Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). [ReplayZhu.lean](proofs/ReplayZhu.lean) replayed 5,725 declarations reachable from nine targets in an empty Lean 4.36.0 kernel. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The replay code adapts `RunTulsiReplay` from the local development based on [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs). See the [license](LICENSE.goldbach-local). OpenAI Codex assisted with formalization, checking and writing.

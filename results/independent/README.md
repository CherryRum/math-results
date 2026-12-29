# Eleven independent Lean studies

**Yulin Liu** · [中文](README.zh-CN.md) · [Three notes on primes and permutations](Three-notes.pdf)

The first three entries are new in this edition. Each study runs separately in Lean 4.36.0 and is independent of the Riemann hypothesis. The two counts give the number of targets checked and the number of declarations replayed. The sets of dependencies overlap.

| Study | Archive | Targets | Declarations |
|:---|:---:|---:|---:|
| [Remainders from three consecutive primes](prime-remainders/README.md) | [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.1.0/prime-remainders-Lean-4.36.0.zip) | 11 | 72,227 |
| [A double-descent counterexample](double-descents/README.md) | [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.1.0/double-descents-Lean-4.36.0.zip) | 9 | 5,725 |
| [Totients at consecutive integers](totient-neighbors/README.md) | [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.1.0/totient-neighbors-Lean-4.36.0.zip) | 8 | 8,629 |
| [Exterior positive mass of bandlimited functions](fourier/README.md) | [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.1.0/fourier-Lean-4.36.0.zip) | 14 | 53,584 |
| [A modified totient equation](mandal/README.md) | [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.1.0/mandal-Lean-4.36.0.zip) | 7 | 75,228 |
| [Multipliers in the Pell equation](pell/README.md) | [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.1.0/pell-Lean-4.36.0.zip) | 8 | 11,546 |
| [Denominators of totient quotients](denominators/README.md) | [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.1.0/denominators-Lean-4.36.0.zip) | 7 | 25,411 |
| [Three extrema with a vanishing moment](one-moment/README.md) | [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.1.0/one-moment-Lean-4.36.0.zip) | 3 | 41,689 |
| [Linear recovery of marked parts](marked-cycles/README.md) | [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.1.0/marked-cycles-Lean-4.36.0.zip) | 50 | 9,748 |
| [Necessary conditions in Lehmer’s problem](lehmer/README.md) | [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.1.0/lehmer-Lean-4.36.0.zip) | 11 | 11,122 |
| [Prime representatives for composite runs](grimm/README.md) | [ZIP](https://github.com/CherryRum/math-results/releases/download/studies-v1.1.0/grimm-Lean-4.36.0.zip) | 12 | 8,243 |

## Verification

With Git, elan and Python 3.9 or later, extract each archive into its own directory. In any one of them, run

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
python3 verify.py
```

Subsequent checks may reuse the first directory’s Mathlib cache by passing its absolute path to `python3 verify.py`. Each `verification.log` records compilation and replay in an empty kernel. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [typesetting source](Three-notes.tex) uses XeTeX and macOS fonts. Each entry gives its sources, licenses and tool acknowledgments. The Lehmer and Grimm studies prove restrictions and a sufficient criterion, respectively.

# OEIS A245212 · Partial results in Lean 4

> [!IMPORTANT]
> **Disclaimer · 免责声明**
>
> **This project has not proved or disproved the OEIS A245212 conjecture.**
>
> **本项目尚未证明或推翻 OEIS A245212 猜想。**
>
> This personal experiment explores AI capabilities in mathematics. AI systems carried out most of the research, developed the proofs and wrote the Lean formalizations. The maintainer coordinated the research and organized the archive.
>
> This work has not undergone formal peer review. Arguments, code, citations and conclusions may contain errors. Lean checks cover only the formal statements and their stated assumptions. The project makes no claim of novelty or academic priority.
>
> These materials are shared for study, research and independent verification. Corrections and further work are welcome. This is an independent project with no official partnership with or endorsement by OpenAI, Google DeepMind or the OEIS Foundation.
>
> 本项目是一项探索 AI 数学能力的个人实验。研究、证明构造和 Lean 形式化主要由 AI 完成，仓库维护者负责协调研究方向、整理资料和归档成果。
>
> 本项目尚未经过正式同行评审。数学推导、代码、文献引用和研究结论均可能存在错误。Lean 核验仅覆盖已形式化的命题及其所列假设。本项目不主张研究成果的原创性或学术优先权。
>
> 所有材料仅供学习、研究和独立验证。欢迎指出错误、提交修正或继续探索。本项目独立开展，与 OpenAI、Google DeepMind 和 OEIS Foundation 均无官方合作关系，也未获得上述机构的背书。

Archived 14 December 2026.

[中文成果与证明边界](docs/RESULTS.zh.md) · [Round index](docs/INDEX.md) · [OEIS](https://oeis.org/A245212)

## Question

Write $τ(n)$ for the number of positive divisors and $σ(n)$ for their sum. For every positive integer $n$, is the following equivalence true?

$$2nτ(n)-\sum_{d\mid n}dτ(d)=σ(n)\quad\Longleftrightarrow\quad n=2^k\text{ for some } k\ge 0.$$

The subtraction is over the integers. The case $n=1$ corresponds to $k=0$.

## Where to start

| Snapshot | Result or open direction |
|---|---|
| [Main R29](main/R29/A245212Three29Solo.lean) | The conjecture holds for integers with at most three distinct prime factors. |
| [Main R33](main/R33/A245212OddFour33.lean) | Any odd counterexample must have at least five distinct prime factors. |
| [Main R37](main/R37/) | Bounds on extensions by a fixed number of prime powers and a possible exceptional prime. |
| [Main R40](main/R40/A245212Length40.lean) | Bounds all but a largest exponent in terms of the number of distinct primes. See `reserve40` and `price40`. |
| [Independent R19](independent/R19/) | Restrictions on how primes in a separated part of a candidate can divide the associated divisor sums. |
| [Draft R20](drafts/Independent-R20/) | Unfinished source fragments. No release or successful build is claimed. |

The case of even numbers with exactly four distinct prime factors remains open here. The general bounds still depend on the number of distinct primes. Useful contributions include a reproducible check, a proof closing a remaining case, or a counterexample with exact arithmetic.

## Reproduce a standalone proof

Install elan and run from the repository root. The toolchain pins Lean 4.33.1 and the Lake manifest pins Mathlib. Allow time and memory for kernel computations, especially R33.

```sh
lake exe cache get
lake env lean -j1 -s 131072 main/R40/A245212Length40.lean
lake env lean -j1 -s 131072 main/R33/A245212OddFour33.lean
lake env lean -j1 -s 131072 independent/R19/Independent-R19.lean
```

Compare the printed axiom dependencies with the adjacent audit file. These are historical snapshots that reuse names. Check them separately. Older modular rounds require their local dependencies to be compiled in order. The public selection includes proofs, reports, and available axiom outputs. Historical build logs, experiment binaries, private notes and prompts are excluded. The archive was checked for integrity at packaging time without a new Lean build. Some reports also contain pen-and-paper arguments outside the scope of the Lean files.

## Attribution

Definitions adapt the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/e9d6584f46a23a9b04d3a5ad09071b6b5cc9f322/FormalConjectures/OEIS/245212.lean). The snapshots add partial proofs and supporting lemmas. Original notices are preserved. [Apache 2.0](LICENSE-upstream.txt) applies to the upstream material. No new repository-wide license is asserted.

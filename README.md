# The local radius of hypercontractivity under tensor powers

Zirun Nie · Qiuzhen College, Tsinghua University · 16 December 2026 · Version 1.0

[Read the paper](https://ghoulrabbit.github.io/local-hypercontractivity/paper.pdf) · [PDF in this repository](paper.pdf) · [Source](paper.tex) · [Permanent version](https://github.com/GhoulRabbit/local-hypercontractivity/tree/v1.0) · [Citation](CITATION.cff)

## Dimension-free hypercontractive neighborhoods

When does a hypercontractive neighborhood have a dimension-free radius?

For a unital trace-preserving completely positive map between finite-dimensional algebras with faithful tracial states, suppose that the one-site map contracts Lᵖ to Lᑫ near the identity. Take positive inputs of mean one. How fast can the radius of contraction shrink on n independent copies, allowing general inputs across the copies? Yi Yu's [local qubit erasure argument](https://github.com/yy5652-hash/open-research-notes-2026/blob/25e6a067f1ce82066b5d09dcb91c142690645d0f/erasure_hypercontractivity/PUBLIC_NOTE.md) allows a neighborhood depending on n.

For $1<p<q<\infty$ and $p\le s<\infty$ let $\rho_n$ be the largest radius up to one for which $\|X-I\|_s\le\rho_n$ implies $\|T^{\otimes n}X\|_q\le\|X\|_p$. Set $b=qs/(s+q-p)$ and

$$
M_n=\|T^{\otimes n}\|_{b\to q},\qquad
\Lambda_n=\sup_{F\ge0,\ F\ne0}\frac{\|T^{\otimes n} F\|_q^q}{\|F\|_p^p\|F\|_s^{q-p}}.
$$

**Theorem 1.1.** A common positive radius exists exactly when every $M_n=1$. Otherwise the radii decay exponentially and $\Lambda_n\rho_n^{q-p}\to q/p$. In both cases

$$
\lim_{n\to\infty}\frac1n\log(1/\rho_n)
=\frac{q}{q-p}\sup_{k\ge1}\frac{\log M_k}{k} .
$$

Proposition 6.1 gives a local stability estimate even in the critical case. Proposition 6.3 identifies high-eigenvalue parts of nearly minimal violations.

## Qubit erasure

* At retention 2/5 the 3-to-6 contraction holds on a common L⁴ ball on every number of qubits, including entangled inputs. The unrestricted 3-to-6 inequality remains open in this work. The last subsection reduces it to a subexponential estimate for projections.
* At retention 99/1000 the 3/2-to-6 inequality has a transition in the exponent s used to measure distance. The critical value lies between 1.549503631 and 1.549503633. A common ball exists at and above the critical value. For s = 3/2, explicit diagonal examples violate the inequality at arbitrarily small distances.

**中文问题**　张量幂下的超收缩不等式在单位元附近成立时，局部半径何时有与维数无关的正下界？半径缩小时，衰减指数和首项常数是多少？对量子擦除通道，保留概率为 2/5 时，任意多个量子比特的三到六次范数不等式是否有统一邻域？论文给出一般判据和渐近等价式，证明后一问题有统一的四次范数邻域。三次范数邻域与全局问题等价。

## Verification

* [Lean scope and rebuild](lean/README.md) · [Report](lean/verification.txt). Five proof modules, 55 lemmas and theorems. Lean checks the full family of diagonal violations in the second example, including the finite product laws and the statement for every positive radius. The general noncommutative results and the transition bounds are proved in the paper.
* Run `python checks/exact.py` with Python 3.11 or newer. It uses exact fractions to verify the transition and rate intervals, the gain in the explicit example and the one-bit Taylor identities. [Expected output](checks/exact-results.txt).
* Run `python checks/matrices.py` with NumPy 2.3.5 for deterministic floating-point checks of the spectral split, gradient, tensor gap and positive increments. [Expected output](checks/matrices-results.txt). These are numerical diagnostics.
* Run XeLaTeX twice on [paper.tex](paper.tex) with Times New Roman and TeX Gyre Termes Math.

## Citation

```text
Zirun Nie. The local radius of hypercontractivity under tensor powers. Preprint, version 1.0, 16 December 2026. https://github.com/GhoulRabbit/local-hypercontractivity/tree/v1.0
```

I set the research direction. Astra, an AI assistant from OpenAI, identified the problem, developed the arguments, checked related work, wrote the manuscript and verification files, and ran the checks. This is a preprint.

# Majorization and Gyires' conjectures on permanents

[![Lean 4 Verification](https://github.com/Mengxu3/GyiresLean/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/Mengxu3/GyiresLean/actions/workflows/lean.yml)

**Hristo Sendov and Mengxu Yuan**

Western University, Canada

This repository contains the Lean 4 formalization of results on Gyires' four conjectures on permanents (1989). Conjectures 2.2 and 3.2 are proved in a stronger form, while Conjectures 2.1 and 3.1 are disproved by an explicit Hermitian positive-definite matrix of order 350. The counterexample extends to every order at least 350.

## Mathematical background

For an $n\times n$ matrix $A$ and $S\subseteq[n]=\{1,\ldots,n\}$, write $A[S]$ for its principal submatrix and define

$$
\operatorname{per}(A)=\sum_{\pi\in\mathfrak S_n}\prod_{i=1}^{n}a_{i,\pi(i)},\qquad p(S)=\operatorname{per}(A[S]),\qquad p(\varnothing)=1.
$$

For $1\le k\le n$, set

$$
P_k=\prod_{\substack{S\subseteq[n]\\|S|=k}}p(S),\qquad
M_k=P_k^{1/\binom{n-1}{k-1}}.
$$

A positive set function $p$ is convex in Gyires' sense if

$$
\prod_{i\in S}p(S\setminus\{i\})\le p(S)^{|S|-1}\qquad (|S|\ge2).
$$

This condition implies $M_k\le M_{k+1}$ by multiplying the local inequalities over the $(k+1)$-element subsets. These are inequalities for permanents analogous to the classical Szász inequalities for determinants, with the direction reversed.

## The four Gyires conjectures

| Conjecture | Matrix class | Assertion | Resolution |
| --- | --- | --- | --- |
| 2.1 | Hermitian positive-definite | Local convexity | Disproved |
| 2.2 | Totally positive | Local convexity | Proved and strengthened |
| 3.1 | Hermitian positive-definite | Monotonicity of normalized products | Disproved |
| 3.2 | Totally positive | Monotonicity of normalized products | Proved and strengthened |

### Conjecture 2.1 — Disproved

Gyires conjectured that every Hermitian positive-definite matrix is convex with respect to the permanent, that is,

$$
\prod_{i\in S}\operatorname{per}(A[S\setminus\{i\}])\le \operatorname{per}(A[S])^{|S|-1}
$$

for every $S\subseteq[n]$ with $|S|\ge2$.

An explicit $350\times350$ Hermitian positive-definite matrix satisfies the strict reverse inequality for $S=[350]$:

$$
\prod_{i=1}^{350}\operatorname{per}(A[[350]\setminus\{i\}])>\operatorname{per}(A)^{349}.
$$

Lean: [`Gyires.Cert.fails_21_31`](Gyires/Statement.lean), [`Gyires.Cert.counterexample350`](Gyires/Native.lean).

### Conjecture 2.2 — Proved and strengthened

Gyires conjectured the same local convexity inequality for every totally positive real matrix (all minors strictly positive).

In fact, it suffices that $A$ has positive entries and nonnegative ordered $2\times2$ minors, i.e.,

$$
a_{ik}a_{j\ell}-a_{i\ell}a_{jk}\ge0\qquad (i<j,\ k<\ell).
$$

For every such positive $TP_2$ matrix, the inequality is strict:

$$
\prod_{i\in S}\operatorname{per}(A[S\setminus\{i\}])<\operatorname{per}(A[S])^{|S|-1}
\qquad (|S|\ge2).
$$

Lean: [`Gyires.tp2_strict`](Gyires/Conjectures.lean), [`Gyires.conjectures_22_32`](Gyires/Conjectures.lean).

### Conjecture 3.1 — Disproved

Gyires conjectured that for every Hermitian positive-definite matrix,

$$
M_1\le M_2\le\cdots\le M_n,
$$

with equality throughout if and only if the matrix is diagonal.

The same order-350 counterexample violates the final inequality:

$$
P_{349}^{1/349}>P_{350}=\operatorname{per}(A).
$$

Thus the proposed monotonicity fails.

Lean: [`Gyires.Cert.fails_21_31`](Gyires/Statement.lean).

### Conjecture 3.2 — Proved and strengthened

Gyires conjectured that the sequence $(M_k)_{k=1}^n$ is increasing for every totally positive matrix.

For every positive $TP_2$ matrix of order $n\ge2$, we obtain the stronger strict inequalities

$$
P_k^{n-k}<P_{k+1}^{k}\qquad (1\le k<n),
$$

or equivalently,

$$
M_1<M_2<\cdots<M_n.
$$

Lean: [`Gyires.tp2_strict`](Gyires/Conjectures.lean), [`Gyires.conjectures_22_32`](Gyires/Conjectures.lean).

## Counterexamples in every order at least 350

Define the ratio

$$
R(A)=\frac{\prod_{i=1}^{n}\operatorname{per}(A[[n]\setminus\{i\}])}{\operatorname{per}(A)^{n-1}}.
$$

For every $n\ge350$, there exists an $n\times n$ Hermitian positive-definite correlation matrix $A$ (so $a_{ii}=1$) with

$$
R(A)>\frac{106}{3}>1.
$$

The construction uses a certified order-350 example, identity-block padding and diagonal normalization. It simultaneously disproves Conjectures 2.1 and 3.1 in every such order.

Lean: [`Gyires.Cert.all_orders`](Gyires/Larger.lean).

## Formalization and verification

The standalone contracts in [`AuditStatements.lean`](AuditStatements.lean) express the mathematical conclusions directly, using matrices indexed by `Fin n`, ordered two-by-two minors, principal permanents and the binomial normalization. The negative contract exhibits a single Hermitian positive-definite matrix violating both inequalities.

| Result | Lean declaration |
| --- | --- |
| Strict local convexity and strict level monotonicity for positive $TP_2$ matrices | [`Gyires.tp2_strict`](Gyires/Conjectures.lean) |
| Conjectures 2.2 and 3.2 | [`Gyires.conjectures_22_32`](Gyires/Conjectures.lean) |
| Counterexample to Conjectures 2.1 and 3.1 | [`Gyires.Cert.fails_21_31`](Gyires/Statement.lean) |
| Certified explicit example | [`Gyires.Cert.counterexample350`](Gyires/Native.lean) |
| Counterexamples in all orders at least 350 | [`Gyires.Cert.all_orders`](Gyires/Larger.lean) |

The v0.2.0 proof inventory comprises 362 named theorems and lemmas. The project has been built and audited on macOS ARM64 and GitHub Actions (Linux).

## Reproduce the verification

Requirements: elan, Git, Python 3 and network access for the first setup. The project pins Lean 4.24.0 and Mathlib v4.24.0 at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. No packages or compiled objects are bundled.

Run from the repository root:

```sh
lake exe cache get
sh verify.sh
```

For individual checks:

```sh
lake build Gyires.Core
lake env lean AuditFive.lean
lake env lean AuditCore.lean
lake build
lake env lean AuditStatements.lean
lake env lean Audit.lean
lake env lean AuditAll.lean > audit-local.txt
python3 check_audit.py audit-local.txt
python3 certificate/verify.py
```

The [GitHub Actions workflow](.github/workflows/lean.yml) runs the complete verification and saves its log as an artifact. Historical logs are available in [`verification/`](verification/). After changing the inventory of named declarations, regenerate the audit with `python3 check_audit.py --regenerate` and rerun verification.

## Proof scope

- The introduction includes the Hermitian spectral comparison in convex-test form and the Szász determinant inequality with its equality criterion. Sections 2–4 cover the system, majorization and application results.
- Section 5 proves the positive results using stable column shifts, a boundary derivative of a quotient, deletion costs and block expansion. The former input `BorderEstimate` is now a theorem. The interlacing and logarithmic derivative bounds are proved separately. See the [Section 5 audit](verification/five.txt) and Brändén, Haglund, Visontai and Wagner, [Proof of the monotone column permanent conjecture](https://arxiv.org/abs/1010.2565), §3.
- Section 6 uses a factorial recurrence. Section 7 uses finite sums and the coefficient inner product on multivariate polynomials. [`Fock.lean`](Gyires/Fock.lean) proves the arbitrary-polynomial lower bound and the homogeneous upper bound, and connects products of linear forms to Gram permanents.
- Section 8 uses an exact integer certificate, with the extension to larger orders in [`Larger.lean`](Gyires/Larger.lean).
- The repository also retains auxiliary analytic results in [`Analytic.lean`](Gyires/Analytic.lean), [`Spacings.lean`](Gyires/Spacings.lean) and [`Marked.lean`](Gyires/Marked.lean). The independent probabilistic argument from an earlier manuscript draft is only partially formalized; in particular, `Gyires.Analytic.of_marked_model` retains model hypotheses. These results are not needed for the four conjectures or the deterministic all-orders theorem.

The formalization establishes the stated mathematical conclusions, sometimes by alternative proofs; it does not claim to reproduce every step of the manuscript verbatim. The manuscript is not required for the Lean build.

## Trust and independent arithmetic

The [audit summary](verification/summary.txt) records 362 named lemmas and theorems: 356 use at most `propext`, `Classical.choice`, and `Quot.sound`; six share the single `native_decide` call in [`Native.lean`](Gyires/Native.lean), adding `Lean.ofReduceBool` and `Lean.trustCompiler`. There are no proof placeholders or project axioms. The positive results have no compiler-trust dependency.

[`Bridge.lean`](Gyires/Bridge.lean) proves correctness of the recurrence for arbitrary input. The native calculation checks the Boolean certificate for the 350 rows in [`Data.lean`](Gyires/Data.lean). The [independent Python checker](certificate/verify.py) uses exact Gaussian-integer division of the full product, while Lean multiplies the remaining factors afresh for each deletion. It requires only the standard library. See the [saved certificate transcript](certificate/result.txt). An optional path to the manuscript allows the Python checker to compare the data against its LaTeX longtable.

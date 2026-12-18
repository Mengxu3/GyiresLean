# Majorization and Gyires’ conjectures on permanents

[![Lean 4 Verification](https://github.com/Mengxu3/GyiresLean/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/Mengxu3/GyiresLean/actions/workflows/lean.yml)

**Hristo Sendov and Mengxu Yuan**  
Western University, Canada

This repository formalizes the resolution of Gyires’ four conjectures on permanents (1989) in Lean 4. The two inequalities hold strictly for totally positive matrices, even under weaker assumptions. A single explicit Hermitian positive-definite matrix of order 350 violates both inequalities.

| Conjecture | Matrix class | Claim | Result |
| --- | --- | --- | --- |
| 2.1 | Hermitian positive-definite | Convexity with respect to the permanent | Disproved |
| 2.2 | Totally positive | Convexity with respect to the permanent | Proved and strengthened |
| 3.1 | Hermitian positive-definite | Monotonicity of normalized products of principal permanents | Disproved |
| 3.2 | Totally positive | Monotonicity of normalized products of principal permanents | Proved and strengthened |

## The two inequalities

Let $A=(a_{ij})$ be an $n\times n$ matrix with $n\ge 2$. Write $[n]=\lbrace 1,\ldots,n\rbrace$ and let $A[S]$ be the principal submatrix indexed by $S\subseteq[n]$. The permanent is

```math
\mathrm{per}(A)=
\sum_{\pi\in\mathfrak{S}_n}\prod_{i=1}^n a_{i,\pi(i)}.
```

### Convexity with respect to the permanent (Conjectures 2.1 and 2.2)

Write $p(S)=\mathrm{per}(A[S])$. Gyires calls $A$ convex with respect to the permanent if every $S\subseteq[n]$ with $|S|\ge 2$ satisfies

```math
\prod_{i\in S}p(S\setminus\lbrace i\rbrace)\le p(S)^{|S|-1}.
```

### Monotonicity of normalized products of principal permanents (Conjectures 3.1 and 3.2)

For $1\le k\le n$, define the product of the principal permanents of order $k$ and its normalized value by

```math
P_k=\prod_{\substack{S\subseteq[n]\\ |S|=k}}p(S),
\qquad
Q_k=P_k^{1/\binom{n-1}{k-1}}.
```

The conjectured chain is

```math
\prod_{i=1}^n a_{ii}=Q_1\le Q_2\le\cdots\le Q_n=\mathrm{per}(A).
```

Conjecture 3.1 also asserts that equality holds throughout exactly when $A$ is diagonal.

## Positive results for Conjectures 2.2 and 3.2

A real matrix is totally positive if all its minors are strictly positive. We only require positive entries and nonnegative minors of order two. We call this the **positive $TP_2$ condition**. Explicitly, all entries are positive and

```math
a_{ik}a_{j\ell}-a_{i\ell}a_{jk}\ge 0
\qquad (i\lt j,\ k\lt\ell).
```

**Conjecture 2.2.** Under this condition, the inequality is strict for every $S\subseteq[n]$ with $|S|\ge 2$,

```math
\prod_{i\in S}p(S\setminus\lbrace i\rbrace)\lt p(S)^{|S|-1}.
```

**Conjecture 3.2.** To prove that the sequence $Q_1,\ldots,Q_n$ is strictly increasing, multiply this inequality over all subsets of size $k+1$. Each subset of size $k$ occurs on the left once for each of the $n-k$ ways to add an index. Thus, for $1\le k\lt n$,

```math
P_k^{n-k}\lt P_{k+1}^{k}
\quad\Longleftrightarrow\quad Q_k\lt Q_{k+1}.
```

The equivalence follows from $k\binom{n-1}{k}=(n-k)\binom{n-1}{k-1}$ and positivity of the products.

## Counterexamples to Conjectures 2.1 and 3.1

A Hermitian positive-definite matrix satisfies $A=A^{\ast}$ and $x^{\ast}Ax\gt 0$ for every nonzero complex vector $x$. For such a matrix, define

```math
R(A)=\frac{\prod_{i=1}^{n}p([n]\setminus\lbrace i\rbrace)}
{\mathrm{per}(A)^{n-1}}
=\frac{P_{n-1}}{P_n^{n-1}}
=\left(\frac{Q_{n-1}}{Q_n}\right)^{n-1}.
```

The bound $R(A)\le 1$ is equivalent both to the inequality in Conjecture 2.1 for $S=[n]$ and to the final inequality in Conjecture 3.1. Our explicit matrix of order 350 satisfies

```math
R(A)\gt\frac{106}{3}\gt 1.
```

In particular, $P_{349}^{1/349}\gt\mathrm{per}(A)$.

**Every order $n\ge 350$.** Adjoining an identity block preserves the ratio. Each new index contributes one factor of the original permanent to the numerator, matching the extra power in the denominator. Positive diagonal scaling $A\mapsto DAD$ also preserves the ratio because each diagonal factor occurs with exponent $2(n-1)$ on both sides. Choosing $d_{ii}=a_{ii}^{-1/2}$ gives a Hermitian positive-definite correlation matrix with the same certified bound.

## Lean declarations

[AuditStatements.lean](AuditStatements.lean) states the conclusions directly for matrices indexed by `Fin n`. Its counterexample statement uses one matrix for both violations.

| Result | Declaration |
| --- | --- |
| Both strict inequalities under the weaker hypotheses | [`Gyires.tp2_strict`](Gyires/Conjectures.lean) |
| Conjectures 2.2 and 3.2 | [`Gyires.conjectures_22_32`](Gyires/Conjectures.lean) |
| Failure of Conjectures 2.1 and 3.1 | [`Gyires.Cert.fails_21_31`](Gyires/Statement.lean) |
| Explicit certificate of order 350 | [`Gyires.Cert.counterexample350`](Gyires/Native.lean) |
| Correlation matrices of every order at least 350 | [`Gyires.Cert.all_orders`](Gyires/Larger.lean) |

## Reproduce the verification

Install elan, Git and Python 3. The first setup requires network access. The project pins Lean 4.24.0 and Mathlib v4.24.0 at commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Dependencies and build artifacts are downloaded or built locally.

From the repository root, run

```sh
lake exe cache get
sh verify.sh
```

The [GitHub Actions workflow](.github/workflows/lean.yml) runs the full verification and archives the log. The project has been checked on macOS ARM64 and Linux. See [historical logs](verification/).

<details>
<summary>Run individual checks</summary>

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

If the inventory of named declarations changes, run `python3 check_audit.py --regenerate` and repeat the verification.

</details>

## Trust and independent arithmetic

The [v0.2.0 audit](verification/summary.txt) covers 362 named theorems and lemmas. The project contains no proof placeholders or project axioms.

- **356 declarations**, including the positive results, use at most `propext`, `Classical.choice` and `Quot.sound`.
- **Six declarations** depend on a single `native_decide` call in [Native.lean](Gyires/Native.lean). This adds `Lean.ofReduceBool` and `Lean.trustCompiler` to their trust assumptions.

[Bridge.lean](Gyires/Bridge.lean) proves the recurrence correct for arbitrary input. The native computation checks the Boolean certificate for the 350 rows in [Data.lean](Gyires/Data.lean).

The [Python checker](certificate/verify.py) uses only the standard library. It computes each deletion by exact Gaussian-integer division of the full product. Lean recomputes the product of the remaining factors for each deletion. See the [certificate transcript](certificate/result.txt). An optional manuscript path lets the checker compare the data with the LaTeX longtable.

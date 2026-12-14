# Majorization and Gyires' conjectures on permanents

[![Lean 4 Verification](https://github.com/Mengxu3/GyiresLean/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/Mengxu3/GyiresLean/actions/workflows/lean.yml)

**Hristo Sendov and Mengxu Yuan**

Western University, Canada

This repository contains the Lean 4 formalization of results on Gyires' four conjectures on permanents (1989). Conjectures 2.2 and 3.2 are proved in a stronger form, while Conjectures 2.1 and 3.1 are disproved by an explicit Hermitian positive-definite matrix of order 350. The counterexample extends to every order at least 350.

## Mathematical background

For an $n\times n$ matrix $A$ and $S\subseteq[n]=\{1,\ldots,n\}$, write $A[S]$ for its principal submatrix and define

$$
\mathrm{per}(A)=\sum_{\pi\in\mathfrak S_n}\prod_{i=1}^{n}a_{i,\pi(i)},\qquad p(S)=\mathrm{per}(A[S]),\qquad p(\varnothing)=1.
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

## The four Gyires conjectures (1989)

Gyires asked whether principal permanents satisfy two types of inequalities: a local inequality comparing a principal submatrix with all of its one-index deletions, and a global inequality comparing the normalized products of principal permanents at successive orders.

There are two matrix classes in his conjectures:

- **Hermitian positive-definite:** a complex matrix satisfying $A=A^*$ and $x^*Ax>0$ for every nonzero complex vector $x$.
- **Totally positive:** a real matrix for which every square minor, with row and column indices taken in increasing order, has strictly positive determinant.

In the following table, $p(S)$, $P_k$ and $M_k$ are as defined above, and $m$ denotes the cardinality of $S$.

| Conjecture | Hypothesis on $A$ | Original assertion | Resolution |
| --- | --- | --- | --- |
| 2.1 | Hermitian positive-definite | $\prod_{i\in S}p(S\setminus\{i\})\le p(S)^{m-1}$ for every $S$ with $m\ge2$ | **False** |
| 2.2 | Totally positive | $\prod_{i\in S}p(S\setminus\{i\})\le p(S)^{m-1}$ for every $S$ with $m\ge2$ | **True; stronger theorem** |
| 3.1 | Hermitian positive-definite | $M_1\le M_2\le\cdots\le M_n$, with equality throughout iff $A$ is diagonal | **False** |
| 3.2 | Totally positive | The sequence $M_1,M_2,\ldots,M_n$ is increasing | **True; stronger theorem** |

### Conjecture 2.1 — False

**Original conjecture.** Every Hermitian positive-definite matrix $A$ is convex with respect to the permanent: for every principal index set $S$ of cardinality $m\ge2$,

$$
\prod_{i\in S}\mathrm{per}(A[S\setminus\{i\}])\le \mathrm{per}(A[S])^{m-1}.
$$

**Our result.** There exists an explicit $350\times350$ Hermitian positive-definite matrix $A$ for which the inequality is reversed on the full index set:

$$
\prod_{i=1}^{350}\mathrm{per}(A[[350]\setminus\{i\}])>\mathrm{per}(A)^{349}.
$$

In fact, the certified ratio of the left-hand side to the right-hand side exceeds $106/3$. Thus positive definiteness does not imply Gyires convexity, even for correlation matrices.

Lean: [Gyires.Cert.fails_21_31](Gyires/Statement.lean), [Gyires.Cert.counterexample350](Gyires/Native.lean), [Gyires.Cert.all_orders](Gyires/Larger.lean).

### Conjecture 2.2 — True, under weaker hypotheses

**Original conjecture.** Every totally positive matrix $A$ is convex with respect to the permanent:

$$
\prod_{i\in S}\mathrm{per}(A[S\setminus\{i\}])\le \mathrm{per}(A[S])^{m-1}
\qquad (m\ge2).
$$

**Our theorem.** It suffices to assume that all entries of $A$ are positive and that every ordered two-by-two minor is nonnegative:

$$
a_{ik}a_{j\ell}\ge a_{i\ell}a_{jk}\qquad (i<j,\ k<\ell).
$$

We call such matrices positive $TP_2$ matrices. Under these weaker assumptions, for every $S$ of cardinality $m\ge2$,

$$
\prod_{i\in S}\mathrm{per}(A[S\setminus\{i\}])<\mathrm{per}(A[S])^{m-1}.
$$

No positivity assumption on minors of order three or higher is needed. Moreover, equality in this local inequality is impossible for these matrices when $m\ge2$.

Lean: [Gyires.tp2_strict](Gyires/Conjectures.lean), [Gyires.conjectures_22_32](Gyires/Conjectures.lean).

### Conjecture 3.1 — False

**Original conjecture.** For every Hermitian positive-definite matrix $A$ of order $n\ge2$, the normalized products of principal permanents satisfy

$$
P_1\le P_2^{1/(n-1)}\le\cdots\le P_k^{1/\binom{n-1}{k-1}}\le\cdots\le P_n,
$$

where $P_1=\prod_{i=1}^n a_{ii}$ and $P_n=\mathrm{per}(A)$. Equality throughout was conjectured to hold if and only if $A$ is diagonal.

**Our result.** The same explicit order-350 matrix from Conjecture 2.1 violates the last inequality:

$$
P_{349}^{1/349}>P_{350}=\mathrm{per}(A).
$$

Indeed, $P_{349}$ is exactly the product of the 350 principal permanents obtained by deleting one index. The conjectured final comparison is equivalent to the local convexity inequality on the full index set, so one counterexample disproves both conjectures.

Lean: [Gyires.Cert.fails_21_31](Gyires/Statement.lean).

### Conjecture 3.2 — True, under weaker hypotheses

**Original conjecture.** For every totally positive matrix $A$, the sequence

$$
\left(P_k^{1/\binom{n-1}{k-1}}\right)_{k=1}^{n}
$$

is increasing.

**Our theorem.** For every positive $TP_2$ matrix of order $n\ge2$, the normalized products are strictly increasing:

$$
P_1<P_2^{1/(n-1)}<\cdots<P_k^{1/\binom{n-1}{k-1}}<\cdots<P_n.
$$

Equivalently, for every $1\le k<n$,

$$
P_k^{n-k}<P_{k+1}^{k}.
$$

To see the connection with Conjecture 2.2, multiply the strict local inequalities over all principal index sets of size $k+1$. Each $k$-element set occurs exactly $n-k$ times on the left, while each right-hand factor has exponent $k$. This gives the displayed power inequality and hence strict monotonicity.

Lean: [Gyires.tp2_strict](Gyires/Conjectures.lean), [Gyires.conjectures_22_32](Gyires/Conjectures.lean).

**In summary:** the local and global inequalities both hold strictly for positive $TP_2$ matrices, and both fail for Hermitian positive-definite matrices in every order at least 350.

## Counterexamples in every order at least 350

Define the ratio

$$
R(A)=\frac{\prod_{i=1}^{n}\mathrm{per}(A[[n]\setminus\{i\}])}{\mathrm{per}(A)^{n-1}}.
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

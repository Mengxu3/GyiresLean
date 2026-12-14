# Majorization and Gyires' conjectures on permanents

[![Lean 4 Verification](https://github.com/Mengxu3/GyiresLean/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/Mengxu3/GyiresLean/actions/workflows/lean.yml)

**Hristo Sendov and Mengxu Yuan**

Western University, Canada

Lean 4 formalization of results on Gyires' conjectures on permanents. Version 0.2.0 includes the conclusions for **all four Gyires conjectures**.

## Start with the statements

[AuditStatements.lean](AuditStatements.lean) states four tests using matrices indexed by `Fin n`. The positive case spells out the 2-by-2 condition, submatrix permanent, deletion product and normalization exponent. The negative case asks for a single Hermitian positive-definite matrix with both strict reversals. A final test asks for the correlation matrix in Appendix B.

| Manuscript | Lean declaration | Result |
| --- | --- | --- |
| §5 | [Gyires.tp2_strict](Gyires/Conjectures.lean) | Strict local and consecutive-level inequalities for positive matrices with all ordered 2-by-2 minors nonnegative |
| 2.2 and 3.2 | [Gyires.conjectures_22_32](Gyires/Conjectures.lean) | Specialization to strictly totally positive matrices |
| 2.1 and 3.1 | [Gyires.Cert.fails_21_31](Gyires/Statement.lean) | Both fail for the same order-350 complex Hermitian positive-definite matrix |
| §8 and Appendix A | [Gyires.Cert.counterexample350](Gyires/Native.lean) | The explicit matrix has ratio greater than 106/3 |
| Extension | [Gyires.Cert.all_orders](Gyires/Larger.lean) | For every order at least 350, a positive-definite Hermitian correlation matrix has ratio greater than 106/3 and violates both inequalities |
| Appendix B | [Gyires.Cert.appendix_B](Gyires/Larger.lean) | The stated existence result at order 16384 follows by a deterministic construction |

## Reproduce

Install elan, Git and Python 3. Use the directory containing `lakefile.toml`. The included manifest pins Mathlib v4.24.0 at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The first setup requires network access. No packages or compiled objects are bundled.

```sh
lake exe cache get
sh verify.sh
```

To inspect just the general results, use the first three commands below. The full build runs the integer calculation, which can take several minutes. Printing every axiom dependency also takes time.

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

The logs in [verification](verification) use local copies of the pinned dependencies. The [build log](verification/build.txt) records a fresh project build and the subsequent addition of two analytic modules. [check_audit.py](check_audit.py) compares the source inventory, explicit print commands, and axiom lists. Running it without arguments checks the archived report. After changing the set of named theorems, run `python3 check_audit.py --regenerate` and repeat the audit. The script is specific to this project's declaration layout. The underlying evidence is Lean's output.

## Proof scope

- The introduction includes the Hermitian spectral comparison in convex-test form and the Szász determinant inequality with its equality criterion. Sections 2–4 cover the system, majorization, and application results.
- The [Section 5 audit](verification/five.txt) gives the full types and dependencies. The former input `BorderEstimate` is now a theorem. The proof uses stable column shifts, a boundary derivative of a quotient, deletion costs and block expansion. The interlacing and logarithmic derivative bounds in Lemma 5.2 are proved separately. For the Ferrers induction see Brändén, Haglund, Visontai and Wagner, [Proof of the monotone column permanent conjecture](https://arxiv.org/abs/1010.2565), §3.
- Section 6 uses a factorial recurrence. Section 7 uses finite sums and the coefficient inner product on multivariate polynomials. [Fock.lean](Gyires/Fock.lean) proves the arbitrary-polynomial lower bound and the homogeneous upper bound, and connects products of linear forms to Gram permanents.
- The deterministic proof of Appendix B pads a certified example by an identity block and normalizes the diagonal. It reuses the Section 8 calculation. The manuscript's **independent probabilistic proof is only partially formalized**. [Analytic.lean](Gyires/Analytic.lean), [Spacings.lean](Gyires/Spacings.lean), and [Marked.lean](Gyires/Marked.lean) prove the tail integrals, the exponential spacing law by convolution, the combination of expectations, the numerical bound, and regularization. Inspect `Gyires.Analytic.of_marked_model` for the remaining assumptions. They include the Gaussian model's factorization and isotropy identities, integrability and moment conditions, the connection to independent exponentials, and the marked-root expectation formula. The order-16384 existence theorem has none of these assumptions.

## Trust and independent arithmetic

The [audit summary](verification/summary.txt) covers 362 named lemmas and theorems. Of these, 356 use at most `propext`, `Classical.choice`, and `Quot.sound`. Six share the single `native_decide` call in [Native.lean](Gyires/Native.lean), adding `Lean.ofReduceBool` and `Lean.trustCompiler`. This step relies on Lean's compiler and runtime. There are no proof placeholders or project axioms. No compiler-trust dependency occurs in the positive results.

[Bridge.lean](Gyires/Bridge.lean) proves correctness of the recurrence on arbitrary input. The native calculation checks the Boolean for the 350 rows in [Data.lean](Gyires/Data.lean). The independent Python check uses exact Gaussian-integer division of the full product, while Lean multiplies the remaining factors afresh for each deletion. It needs only the standard library. With an optional manuscript path, `python3 certificate/verify.py /path/to/paper.tex` also checks the LaTeX longtable. The [saved transcript](certificate/result.txt) includes the source hash. The manuscript is not required for the Lean build.

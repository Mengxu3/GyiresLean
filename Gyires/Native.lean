import Gyires.Data
import Gyires.Bridge

/-!
# Explicit counterexample, including the native arithmetic check

The only use of native_decide in the project is the closed Boolean below.
Users who do not want to trust Lean's compiler can import Gyires.Core
and use Gyires.Cert.conclusion with an independent proof of this Boolean.
-/
open Finset
open scoped ComplexOrder
namespace Gyires.Cert

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem arithmetic350 : check D point univ = true := by native_decide

noncomputable def C : Matrix (Fin 350) (Fin 350) ℂ := gram2 (asC ∘ point) (10^8)
noncomputable def H : Matrix (Fin 350) (Fin 350) ℂ := target (asC ∘ point) (10^8) 122150

theorem C_bounds : 106 < ratio (realPer C) univ ∧ ratio (realPer C) univ < 107 := by
  have hp : Positive univ (realPer C) := gram2_positive _ (by norm_num)
  have hh := hp univ (Subset.refl _) univ_nonempty
  rw [ratio,lt_div_iff₀ (pow_pos hh _), div_lt_iff₀ (pow_pos hh _)]
  have h := check_correct D point univ arithmetic350
  simpa only [C,realPer,deletion,gram2_permanent,D,Complex.ofReal_pow,Complex.ofReal_ofNat,
    Int.cast_pow,Int.cast_ofNat] using h

theorem H_positive : H.PosDef := order350_pd _

/-- Theorem 8.2, including the two violations in the introduction. -/
theorem counterexample350 :
    H.PosDef ∧ 106/3 < ratio (realPer H) univ ∧ ¬ Convex univ (realPer H) ∧
    normalized true univ (realPer H) 350 < normalized true univ (realPer H) 349 := by
  refine ⟨H_positive, ?_⟩
  have h := conclusion (d := D) (by unfold D; norm_num) point univ (by simp) arithmetic350
  change 106/3 < ratio (realPer H) univ ∧ _
  norm_num [D,H] at h ⊢
  exact h

end Gyires.Cert

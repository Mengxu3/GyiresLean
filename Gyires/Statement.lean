import Gyires.Native
import Gyires.Reality

/-! # An explicit complex Hermitian positive-definite counterexample

The statement below spells out both failures using actual principal
permanents. All the complex permanents occurring in the example are real
and strictly positive. The function realPer simply reads their real parts.
-/
open Finset
open scoped ComplexOrder
namespace Gyires.Cert

theorem H_entry (i j : Fin 350) :
    H i j = 122150 * (asC (point i) * star (asC (point j)) + (10:ℂ)^16) +
      if i = j then ((Complex.normSq (asC (point i)):ℂ) + (10:ℂ)^16) else 0 := by
  rw [H,target,Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,gram2_apply,
    Matrix.diagonal_apply]
  by_cases hi : i = j <;> simp [diagonal2,hi] <;> norm_num

theorem H_principals (S : Finset (Fin 350)) :
    0 < realPer H S ∧ principal H S = (realPer H S : ℂ) :=
  ⟨target_pos _ (by norm_num) (by norm_num) S, target_real _ _ (by norm_num) S⟩

theorem fails_21_31 :
    ∃ A : Matrix (Fin 350) (Fin 350) ℂ, A.IsHermitian ∧ A.PosDef ∧
      (∀ S, 0 < realPer A S ∧ principal A S = (realPer A S : ℂ)) ∧
      (realPer A univ)^349 < (∏ i : Fin 350, realPer A (univ.erase i)) ∧
      normalized true univ (realPer A) 350 < normalized true univ (realPer A) 349 := by
  obtain ⟨hp,hr,_,hl⟩ := counterexample350
  refine ⟨H,hp.isHermitian,hp,H_principals,?_,hl⟩
  have h : 1 < ratio (realPer H) univ := lt_trans (by norm_num : (1:ℝ) < 106/3) hr
  rw [ratio,lt_div_iff₀ (pow_pos (H_principals _).1 _),one_mul] at h
  simpa only [card_univ,Fintype.card_fin,show 350-1 = 349 by rfl,deletion] using h

end Gyires.Cert

import Gyires.Padding
import Gyires.Statement

/-! The existence theorem of Appendix B, by a deterministic construction.
The only computational input is the Section 8 certificate. -/
open Finset
open scoped ComplexOrder
namespace Gyires.Cert

theorem all_orders {n : ℕ} (hn : 350 ≤ n) :
    ∃ M : Matrix (Fin n) (Fin n) ℂ, M.IsHermitian ∧ M.PosDef ∧ (∀ i, M i i = 1) ∧
      (∀ S, 0 < realPer M S ∧ principal M S = (realPer M S:ℂ)) ∧
      106/3 < ratio (realPer M) univ ∧ ¬ Convex univ (realPer M) ∧
      normalized true univ (realPer M) n < normalized true univ (realPer M) (n-1) := by
  obtain ⟨M,hp,hu,he⟩ := target_embed (Fin.castLEEmb hn) (asC ∘ point)
    (show (0:ℝ) < 10^8 by norm_num) (show (0:ℝ) < 122150 by norm_num)
  have hr : 106/3 < ratio (realPer M) univ := he.symm ▸ counterexample350.2.1
  have hs : ∀ S, 0 < realPer M S ∧ principal M S = (realPer M S:ℂ) := by
    obtain ⟨u,h,hu'⟩ := correlation_repr hp.posSemidef hu
    rw [h]
    exact fun S => ⟨Words.gram_unit_pos u hu' S,Words.principal_gram_real u S⟩
  have hf := fails_both (U := univ) (a := realPer M) (fun S _ _ => (hs S).1)
    (by rw [card_univ,Fintype.card_fin]; omega) (lt_trans (by norm_num : (1:ℝ) < 106/3) hr)
  rw [card_univ,Fintype.card_fin] at hf
  exact ⟨M,hp.isHermitian,hp,hu,hs,hr,hf⟩

theorem appendix_B :
    ∃ M : Matrix (Fin 16384) (Fin 16384) ℂ, M.IsHermitian ∧ M.PosDef ∧
      (∀ i, M i i = 1) ∧ 1 < ratio (realPer M) univ := by
  obtain ⟨M,h,hp,hu,_,hr,_⟩ := all_orders (n := 16384) (by norm_num)
  exact ⟨M,h,hp,hu,lt_trans (by norm_num : (1:ℝ) < 106/3) hr⟩

end Gyires.Cert

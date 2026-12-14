import Gyires.Levels

/-! # Strict propagation and the last inequality of Conjecture 3.1 -/
open Finset
noncomputable section
namespace Gyires
variable {α : Type*} [DecidableEq α] {U T : Finset α} {a : System α} {k : ℕ} {b : Bool}

lemma step_lt_iff (ha : Positive U a) (hk : 1 ≤ k) (hl : k < U.card) :
    normalized b U a k < normalized b U a (k+1) ↔
      (∑ S ∈ U.powersetCard (k+1), ∑ i ∈ S, g b a (S.erase i)) <
      ∑ S ∈ U.powersetCard (k+1), (S.card:ℝ) * g b a S := by
  obtain ⟨c,hc,hx,hy⟩ := common_factor b ha hk hl
  simp only [flags,sum_sigma,X,Y,sum_const,nsmul_eq_mul] at hx hy
  rw [hx,hy,mul_lt_mul_iff_right₀ hc,Real.log_lt_log_iff (normalized_pos b ha hk)
    (normalized_pos b ha (by omega))]

lemma local_lt_iff (ha : Positive U a) (ht : T ⊆ U) (hm : 2 ≤ T.card) :
    deletion a T < a T ^ degree b T.card ↔
    (∑ i ∈ T, g b a (T.erase i)) < (T.card:ℝ) * g b a T := by
  obtain ⟨h1,h2⟩ := scaled_logs b ha ht hm
  rw [← Real.log_lt_log_iff (ha.del ht hm)
    (pow_pos (ha T ht (card_pos.mp (by omega))) _),h1,h2,
    mul_lt_mul_iff_right₀ (scale_pos b (by omega))]

theorem strict_propagation (ha : Positive U a)
    (hs : ∀ T ⊆ U, 2 ≤ T.card → deletion a T < a T ^ degree b T.card)
    (hk : 1 ≤ k) (hl : k < U.card) :
    normalized b U a k < normalized b U a (k+1) := by
  rw [step_lt_iff ha hk hl]
  refine sum_lt_sum_of_nonempty (powersetCard_nonempty.mpr hl) ?_
  intro S hS
  obtain ⟨ht,hc⟩ := mem_powersetCard.mp hS
  exact (local_lt_iff ha ht (by omega)).mp (hs S ht (by omega))

/-- The level n-1 to n step is exactly the comparison on the single full set. -/
theorem last_step_iff (ha : Positive U a) (hm : 2 ≤ U.card) :
    normalized b U a (U.card-1) ≤ normalized b U a U.card ↔
      deletion a U ≤ a U ^ degree b U.card := by
  have hk : 1 ≤ U.card-1 := by omega
  obtain ⟨c,hc,hx,hy⟩ := common_factor b ha hk (by omega)
  rw [show U.card-1+1 = U.card by omega] at hy
  simp only [flags,sum_sigma,X,Y, show U.card-1+1 = U.card by omega,
    powersetCard_self,sum_singleton,sum_const,nsmul_eq_mul] at hx hy
  obtain ⟨h1,h2⟩ := scaled_logs b ha (Subset.refl U) hm
  rw [← Real.log_le_log_iff (ha.del (Subset.refl U) hm)
    (pow_pos (ha U (Subset.refl U) (card_pos.mp (by omega))) _),h1,h2,
    mul_le_mul_iff_right₀ (scale_pos b (by omega)),hx,hy,mul_le_mul_iff_right₀ hc,
    Real.log_le_log_iff (normalized_pos b ha hk) (normalized_pos b ha (by omega))]

def ratio (a : System α) (U : Finset α) := deletion a U / a U ^ (U.card-1)

/-- One strict violation defeats both inequalities. -/
theorem fails_both (ha : Positive U a) (hm : 2 ≤ U.card) (hr : 1 < ratio a U) :
    ¬ Convex U a ∧ normalized true U a U.card < normalized true U a (U.card-1) := by
  rw [ratio,lt_div_iff₀ (pow_pos (ha U (Subset.refl U) (card_pos.mp (by omega))) _),
    one_mul] at hr
  refine ⟨fun h => hr.not_ge (h U (Subset.refl U) hm),?_⟩
  rw [← not_le,last_step_iff ha hm]
  exact hr.not_ge

end Gyires

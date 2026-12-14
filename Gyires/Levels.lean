import Gyires.Systems

/-!
# Corollary 2.3 and Proposition 1.2

Double count flags via (T,i) ↔ (T.erase i,i). The final inequalities use
real powers of the original products, with both binomial normalizations.
-/
open Finset
noncomputable section
namespace Gyires
variable {α : Type*} [DecidableEq α]
variable {U : Finset α} {k : ℕ} {a : System α} {b : Bool}

def P (U : Finset α) (a : System α) (k : ℕ) :=
  ∏ S ∈ U.powersetCard k, a S

def denom (b : Bool) (n k : ℕ) :=
  if b then (n-1).choose (k-1) else n.choose k

def normalized (b : Bool) (U : Finset α) (a : System α) (k : ℕ) :=
  P U a k ^ (1 / (denom b U.card k : ℝ))

theorem denom_pos (b : Bool) {n : ℕ} (hk : k ≤ n) : 0 < denom b n k := by
  cases b <;> simp only [denom, Bool.false_eq_true, if_false, if_true] <;>
    exact Nat.choose_pos (by omega)

lemma sum_X (U : Finset α) (k : ℕ) (f : System α) :
    ∑ p ∈ flags U k, X f p = ((U.card - k : ℕ) : ℝ) * ∑ S ∈ U.powersetCard k, f S := by
  let B : Finset (Flag α) := (U.powersetCard k).sigma fun S => U \ S
  have hleft : ∀ p ∈ flags U k, p.1 ⊆ U ∧ p.1.card = k+1 ∧ p.2 ∈ p.1 := by
    simp [flags, mem_powersetCard, and_assoc]
  have hright : ∀ p ∈ B, p.1 ⊆ U ∧ p.1.card = k ∧ p.2 ∈ U ∧ p.2 ∉ p.1 := by
    simp [B, mem_powersetCard, and_assoc]
  calc
    _ = ∑ p ∈ B, f p.1 := by
      refine sum_bij' (fun p _ => ⟨p.1.erase p.2,p.2⟩)
        (fun p _ => ⟨insert p.2 p.1,p.2⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro p hp
        obtain ⟨ht,hc,hi⟩ := hleft p hp
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr
          ⟨(erase_subset _ _).trans ht, by simp [card_erase_of_mem hi, hc]⟩,
          mem_sdiff.mpr ⟨ht hi, notMem_erase _ _⟩⟩
      · intro p hp
        obtain ⟨ht,hc,hi,hn⟩ := hright p hp
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi ht,
          by simp [card_insert_of_notMem hn,hc]⟩,mem_insert_self _ _⟩
      · rintro ⟨T,i⟩ hp
        simp [insert_erase (show i ∈ T from (hleft ⟨T,i⟩ hp).2.2)]
      · rintro ⟨T,i⟩ hp
        simp [erase_insert (show i ∉ T from (hright ⟨T,i⟩ hp).2.2.2)]
    _ = _ := by
      unfold B
      rw [sum_sigma,mul_sum]
      refine sum_congr rfl fun S hs => ?_
      obtain ⟨ht,hc⟩ := mem_powersetCard.mp hs
      simp [card_sdiff_of_subset ht,hc]

omit [DecidableEq α] in
lemma sum_Y (U : Finset α) (k : ℕ) (f : System α) :
    ∑ p ∈ flags U k, Y f p = ((k + 1 : ℕ) : ℝ) * ∑ T ∈ U.powersetCard (k+1), f T := by
  unfold flags Y
  rw [sum_sigma, mul_sum]
  exact sum_congr rfl fun T ht => by simp [(mem_powersetCard.mp ht).2]

omit [DecidableEq α] in
lemma pos_on_level (ha : Positive U a) (hk : 1 ≤ k) :
    ∀ S ∈ U.powersetCard k, 0 < a S := by
  intro S hs
  obtain ⟨ht,hc⟩ := mem_powersetCard.mp hs
  exact ha S ht (card_pos.mp (by omega))

omit [DecidableEq α] in
lemma sum_g (b : Bool) (ha : Positive U a) (hk : 1 ≤ k) :
    ∑ S ∈ U.powersetCard k, g b a S = Real.log (P U a k) / scale b k := by
  unfold P
  rw [Real.log_prod _ _ (fun S h => (pos_on_level ha hk S h).ne'), div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun S h => by rw [g, (mem_powersetCard.mp h).2,div_eq_mul_inv]

omit [DecidableEq α] in
lemma log_normalized (b : Bool) (ha : Positive U a) (hk : 1 ≤ k) :
    Real.log (normalized b U a k) = Real.log (P U a k) / (denom b U.card k : ℝ) := by
  have hp : 0 < P U a k := prod_pos (pos_on_level ha hk)
  rw [normalized,Real.log_rpow hp,one_div,mul_comm,div_eq_mul_inv]

lemma weights (b : Bool) {n : ℕ} (hk : 1 ≤ k) (hl : k < n) :
    ((n-k : ℕ) : ℝ) * denom b n k / scale b k =
      ((k+1 : ℕ) : ℝ) * denom b n (k+1) / scale b (k+1) := by
  cases b
  · simp only [denom, scale, Bool.false_eq_true, if_false, div_one]
    exact_mod_cast (by simpa only [mul_comm] using (Nat.choose_succ_right_eq n k).symm :
      (n-k) * n.choose k = (k+1) * n.choose (k+1))
  have he : (n-k) * (n-1).choose (k-1) = k * (n-1).choose k := by
    have h := Nat.choose_succ_right_eq (n-1) (k-1)
    rw [show k-1+1 = k by omega, show n-1-(k-1) = n-k by omega] at h
    simpa only [mul_comm] using h.symm
  have he' : ((n-k : ℕ) : ℝ) * (n-1).choose (k-1) = (k : ℝ) * (n-1).choose k := by
    exact_mod_cast he
  simp only [denom,scale,if_true,Nat.add_sub_cancel]
  rw [he',mul_div_cancel_left₀ _ (by positivity : (k:ℝ) ≠ 0),
     mul_div_cancel_left₀ _ (by positivity : ((k+1:ℕ):ℝ) ≠ 0)]

lemma common_factor (b : Bool) (ha : Positive U a) (hk : 1 ≤ k) (hl : k < U.card) :
    ∃ c : ℝ, 0 < c ∧
    (∑ p ∈ flags U k, X (g b a) p) = c * Real.log (normalized b U a k) ∧
    (∑ p ∈ flags U k, Y (g b a) p) = c * Real.log (normalized b U a (k+1)) := by
  have hd : 0 < (denom b U.card k : ℝ) := by exact_mod_cast denom_pos b hl.le
  have hd' : 0 < (denom b U.card (k+1) : ℝ) := by exact_mod_cast denom_pos b hl
  have hs := scale_pos b hk
  have hs' := scale_pos b (show 0 < k+1 by omega)
  have hn : 0 < U.card - k := by omega
  refine ⟨((U.card-k : ℕ) : ℝ) * denom b U.card k / scale b k, by positivity, ?_, ?_⟩
  · rw [sum_X, sum_g b ha hk, log_normalized b ha hk]
    field_simp
  · rw [weights b hk hl,sum_Y, sum_g b ha (by omega),log_normalized b ha (by omega)]
    field_simp

omit [DecidableEq α] in
theorem normalized_pos (b : Bool) (ha : Positive U a) (hk : 1 ≤ k) :
    0 < normalized b U a k :=
  Real.rpow_pos_of_pos (prod_pos (pos_on_level ha hk)) _

theorem normalized_le_of_sum (ha : Positive U a) (hk : 1 ≤ k) (hl : k < U.card)
    (h : (∑ p ∈ flags U k, X (g b a) p) ≤ ∑ p ∈ flags U k, Y (g b a) p) :
    normalized b U a k ≤ normalized b U a (k+1) := by
  obtain ⟨c,hc,h1,h2⟩ := common_factor b ha hk hl
  rwa [h1,h2,mul_le_mul_iff_right₀ hc,Real.log_le_log_iff
    (normalized_pos b ha hk) (normalized_pos b ha (by omega))] at h

theorem normalized_ge_of_sum (ha : Positive U a) (hk : 1 ≤ k) (hl : k < U.card)
    (h : (∑ p ∈ flags U k, Y (g b a) p) ≤ ∑ p ∈ flags U k, X (g b a) p) :
    normalized b U a (k+1) ≤ normalized b U a k := by
  obtain ⟨c,hc,h1,h2⟩ := common_factor b ha hk hl
  rwa [h1,h2,mul_le_mul_iff_right₀ hc,Real.log_le_log_iff
    (normalized_pos b ha (by omega)) (normalized_pos b ha hk)] at h

theorem Upper.propagate (h : Upper b U a) (ha : Positive U a) (hk : 1 ≤ k) (hl : k < U.card) :
    normalized b U a k ≤ normalized b U a (k+1) :=
  normalized_le_of_sum ha hk hl (h.level ha hk).total

theorem Lower.propagate (h : Lower b U a) (ha : Positive U a) (hk : 1 ≤ k) (hl : k < U.card) :
    normalized b U a (k+1) ≤ normalized b U a k :=
  normalized_ge_of_sum ha hk hl (h.level ha hk).total

end Gyires

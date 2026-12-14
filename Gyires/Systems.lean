import Gyires.Weak

/-!
# Gyires systems (Definition 1.1 and Theorem 2.2)

Use an arbitrary finite ground set U. A flag (T,i) encodes the pair (T.erase i,T).
The parameter b is true for convex/concave and false for the two quasi cases.
-/
open Finset
noncomputable section
namespace Gyires
variable {α : Type*} [DecidableEq α]

abbrev System (α : Type*) := Finset α → ℝ
abbrev Flag (α : Type*) := Σ _ : Finset α, α

def Positive (U : Finset α) (a : System α) : Prop :=
  ∀ S ⊆ U, S.Nonempty → 0 < a S

def degree (b : Bool) (m : ℕ) := if b then m - 1 else m
def scale (b : Bool) (m : ℕ) : ℝ := if b then m else 1
def g (b : Bool) (a : System α) : System α :=
  fun S => Real.log (a S) / scale b S.card

def deletion (a : System α) (T : Finset α) := ∏ i ∈ T, a (T.erase i)
def Upper (b : Bool) (U : Finset α) (a : System α) : Prop :=
  ∀ T ⊆ U, 2 ≤ T.card → deletion a T ≤ a T ^ degree b T.card
def Lower (b : Bool) (U : Finset α) (a : System α) : Prop :=
  ∀ T ⊆ U, 2 ≤ T.card → a T ^ degree b T.card ≤ deletion a T

abbrev Convex := @Upper α _ true
abbrev Concave := @Lower α _ true
abbrev QuasiConvex := @Upper α _ false
abbrev QuasiConcave := @Lower α _ false

def flags (U : Finset α) (k : ℕ) : Finset (Flag α) :=
  (U.powersetCard (k+1)).sigma fun T => T

def X (f : System α) : Flag α → ℝ := fun p => f (p.1.erase p.2)
def Y (f : System α) : Flag α → ℝ := fun p => f p.1

def localSuper (U : Finset α) (f : System α) : Prop :=
  ∀ T ⊆ U, 2 ≤ T.card → Super T (fun _ => f T) (fun i => f (T.erase i))
def localWeak (U : Finset α) (f : System α) : Prop :=
  ∀ T ⊆ U, 2 ≤ T.card → Weak T (fun _ => f T) (fun i => f (T.erase i))

variable {U T : Finset α} {a : System α} {b : Bool} {k : ℕ}

lemma erased_nonempty (hT : 2 ≤ T.card) {i : α} (hi : i ∈ T) :
    (T.erase i).Nonempty := by
  rw [← card_pos, card_erase_of_mem hi]
  omega

theorem scale_pos (b : Bool) {m : ℕ} (h : 0 < m) : 0 < scale b m := by
  cases b <;> simp [scale, h]

lemma Positive.del (ha : Positive U a) (ht : T ⊆ U) (hm : 2 ≤ T.card) :
    0 < deletion a T :=
  prod_pos fun i hi => ha _ ((erase_subset i T).trans ht) (erased_nonempty hm hi)

lemma scaled_logs (b : Bool) (ha : Positive U a) (ht : T ⊆ U) (hm : 2 ≤ T.card) :
    Real.log (deletion a T) =
      scale b (T.card-1) * (∑ i ∈ T, g b a (T.erase i)) ∧
    Real.log (a T ^ degree b T.card) =
      scale b (T.card-1) * ((T.card : ℝ) * g b a T) := by
  have hp : 0 < (T.card : ℝ) := by exact_mod_cast (show 0 < T.card by omega)
  have hp' := scale_pos b (show 0 < T.card - 1 by omega)
  constructor
  · unfold deletion
    rw [Real.log_prod _ _ (fun i hi =>
        (ha _ ((erase_subset i T).trans ht) (erased_nonempty hm hi)).ne'), mul_sum]
    apply sum_congr rfl
    intro i hi
    unfold g
    rw [card_erase_of_mem hi, mul_div_cancel₀ _ hp'.ne']
  · rw [Real.log_pow]
    cases b
    · simp [degree, g, scale]
    · simp only [degree, g, scale, if_true]
      rw [mul_div_cancel₀ _ hp.ne']

/-- The two local equivalences of Theorem 2.2(1),(3). -/
theorem upper_iff_super (ha : Positive U a) :
    Upper b U a ↔ localSuper U (g b a) := by
  unfold Upper localSuper
  refine forall_congr' fun T => forall_congr' fun ht => forall_congr' fun hm => ?_
  obtain ⟨h1,h2⟩ := scaled_logs b ha ht hm
  rw [super_const_iff, ← Real.log_le_log_iff (ha.del ht hm)
    (pow_pos (ha T ht (card_pos.mp (by omega))) _), h1, h2,
    mul_le_mul_iff_right₀ (scale_pos b (by omega))]

/-- The two local equivalences of Theorem 2.2(2),(4). -/
theorem lower_iff_weak (ha : Positive U a) :
    Lower b U a ↔ localWeak U (g b a) := by
  unfold Lower localWeak
  refine forall_congr' fun T => forall_congr' fun ht => forall_congr' fun hm => ?_
  obtain ⟨h1,h2⟩ := scaled_logs b ha ht hm
  rw [weak_const_iff, ← Real.log_le_log_iff
    (pow_pos (ha T ht (card_pos.mp (by omega))) _) (ha.del ht hm), h1, h2,
    mul_le_mul_iff_right₀ (scale_pos b (by omega))]

theorem localSuper.level {f : System α} (h : localSuper U f) (hk : 1 ≤ k) :
    Super (flags U k) (Y f) (X f) := by
  apply super_sigma
  intro T hT
  obtain ⟨ht,hc⟩ := mem_powersetCard.mp hT
  exact h T ht (by omega)

theorem localWeak.level {f : System α} (h : localWeak U f) (hk : 1 ≤ k) :
    Weak (flags U k) (Y f) (X f) := by
  apply weak_sigma
  intro T hT
  obtain ⟨ht,hc⟩ := mem_powersetCard.mp hT
  exact h T ht (by omega)

theorem Upper.level (h : Upper b U a) (ha : Positive U a) (hk : 1 ≤ k) :
    Super (flags U k) (Y (g b a)) (X (g b a)) :=
  ((upper_iff_super ha).mp h).level hk

theorem Lower.level (h : Lower b U a) (ha : Positive U a) (hk : 1 ≤ k) :
    Weak (flags U k) (Y (g b a)) (X (g b a)) :=
  ((lower_iff_weak ha).mp h).level hk

end Gyires

import Gyires.Expansion

/-! # Theorem 6.1, including zero diagonal entries

The proof uses factorial moments directly, instead of integration and a limiting
argument. Nonnegative weights suffice, even for the product inequality at zeros.
-/
open Finset
noncomputable section
namespace Gyires
variable {α : Type*} [DecidableEq α] {U S T : Finset α} {f : System α}

/-- An adjacent multiplicative comparison, with no division at zeros. -/
def Adjacent (f : System α) : Prop :=
  ∀ (S : Finset α) (i j : α), i ∉ S → j ∈ S →
    f (insert i (S.erase j)) * f S ≤ f (insert i S) * f (S.erase j)

lemma deletion_step (hp : ∀ S, 0 ≤ f S) (ha : Adjacent f) {i : α} (hi : i ∉ S)
    (ih : deletion f S * f S ≤ f S ^ S.card) :
    deletion f (insert i S) ≤ f (insert i S) ^ S.card := by
  have hd : deletion f (insert i S) =
      f S * ∏ j ∈ S, f (insert i (S.erase j)) := by
    rw [deletion,prod_insert hi,erase_insert hi]
    congr 1
    exact prod_congr rfl fun j hj => by
      rw [erase_insert_of_ne (show i ≠ j by rintro rfl; contradiction)]
  rw [hd]
  rcases (hp S).eq_or_lt with hz | hs
  · rw [← hz,zero_mul]
    exact pow_nonneg (hp _) _
  apply le_of_mul_le_mul_right _ (pow_pos hs S.card)
  have hl := prod_le_prod (s := S)
    (fun j _ => mul_nonneg (hp (insert i (S.erase j))) (hp S)) (ha S i · hi ·)
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const] at hl
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left hl (hp S)).trans
  rw [mul_left_comm,← show deletion f S = ∏ j ∈ S, f (S.erase j) from rfl,
    mul_comm (f S) (deletion f S)]
  exact mul_le_mul_of_nonneg_left ih (pow_nonneg (hp _) _)

lemma deletion_mul (h0 : f ∅ = 1) (hp : ∀ S, 0 ≤ f S) (ha : Adjacent f) (T : Finset α) :
    deletion f T * f T ≤ f T ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp [deletion,h0]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,pow_succ]
    exact mul_le_mul_of_nonneg_right (deletion_step hp ha hi ih) (hp _)

theorem convex_of_adjacent (h0 : f ∅ = 1) (hp : ∀ S, 0 ≤ f S) (ha : Adjacent f) :
    Convex U f := by
  intro T _ hm
  change deletion f T ≤ f T ^ (T.card-1)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
  let S := T.erase i
  have hn : i ∉ S := notMem_erase i T
  have he : insert i S = T := insert_erase hi
  rw [← he,card_insert_of_notMem hn,Nat.add_sub_cancel]
  exact deletion_step hp ha hn (deletion_mul h0 hp ha S)

def moments (d x : α → ℝ) (m : ℕ) (S : Finset α) : ℝ :=
  ∑ W ∈ S.powerset, (((m + W.card).factorial : ℝ) * ∏ i ∈ W, x i) *
    ∏ i ∈ S \ W, d i

variable {d x : α → ℝ}

lemma moments_nonneg (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, 0 ≤ x i) (m : ℕ) (S : Finset α) :
    0 ≤ moments d x m S :=
  sum_nonneg fun W _ => mul_nonneg
    (mul_nonneg (by positivity) (prod_nonneg fun i _ => hx i)) (prod_nonneg fun i _ => hd i)

@[simp] lemma moments_empty (d x : α → ℝ) (m : ℕ) : moments d x m ∅ = m.factorial := by
  simp [moments]

lemma moments_insert (d x : α → ℝ) (m : ℕ) {i : α} (hi : i ∉ S) :
    moments d x m (insert i S) = d i * moments d x m S + x i * moments d x (m+1) S := by
  unfold moments
  rw [sum_powerset_insert hi,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun W hW => ?_
    have hn : i ∉ W := fun hh => hi (mem_powerset.mp hW hh)
    rw [insert_sdiff_of_notMem S hn,prod_insert (show i ∉ S \ W by simp [hi])]
    ring
  · refine sum_congr rfl fun W hW => ?_
    have hn : i ∉ W := fun hh => hi (mem_powerset.mp hW hh)
    rw [insert_sdiff_insert,sdiff_insert_of_notMem hi,card_insert_of_notMem hn,
      prod_insert hn, show m + (W.card + 1) = m+1 + W.card by omega]
    ring

/-- All two-by-two Hankel inequalities for the moments. -/
lemma moments_logconvex (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, 0 ≤ x i) (S : Finset α)
    {m l : ℕ} (h : m ≤ l) :
    moments d x (m+1) S * moments d x l S ≤ moments d x m S * moments d x (l+1) S := by
  induction S using Finset.induction_on generalizing m l with
  | empty =>
    simp only [moments_empty,Nat.factorial_succ,Nat.cast_mul]
    have hh : ((m+1:ℕ) : ℝ) ≤ ((l+1:ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ h
    calc
      _ ≤ ((l+1:ℕ) : ℝ) * m.factorial * l.factorial := by gcongr
      _ = _ := by ring
  | @insert i S hi ih =>
    simp only [moments_insert d x _ hi]
    have h1 := mul_le_mul_of_nonneg_left (ih h) (sq_nonneg (d i))
    have h2 := mul_le_mul_of_nonneg_left (ih (Nat.succ_le_succ h)) (sq_nonneg (x i))
    have h3 : moments d x (m+1+1) S * moments d x l S ≤
        moments d x m S * moments d x (l+1+1) S := by
      rcases h.eq_or_lt with rfl|hlt
      · exact le_of_eq (mul_comm _ _)
      · exact (ih (show m+1 ≤ l from hlt)).trans (ih (Nat.le_succ_of_le hlt.le))
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (hd i) (hx i))
    linarith only [h1,h2,h4]

lemma moments_adjacent (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, 0 ≤ x i) :
    Adjacent (moments d x 0) := by
  intro S i j hi hj
  have hn : i ∉ S.erase j := fun h => hi (erase_subset _ _ h)
  have hh (m : ℕ) : moments d x m S =
      d j * moments d x m (S.erase j) + x j * moments d x (m+1) (S.erase j) := by
    simpa only [insert_erase hj] using moments_insert d x m (notMem_erase j S)
  rw [moments_insert d x _ hn, moments_insert d x _ hi, hh 0, hh 1]
  have hl := moments_logconvex hd hx (S.erase j) (show 0 ≤ 1 by decide)
  have he := mul_le_mul_of_nonneg_left hl (mul_nonneg (hx i) (hx j))
  linarith only [he]

theorem moments_convex (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, 0 ≤ x i) :
    Convex U (moments d x 0) :=
  convex_of_adjacent (by simp) (moments_nonneg hd hx 0) (moments_adjacent hd hx)

def perturbed (d : α → ℝ) (u : α → ℂ) : Matrix α α ℂ :=
  Matrix.of (fun i j => u i * star (u j)) + Matrix.diagonal (fun i => (d i : ℂ))

theorem perturbed_formula (d : α → ℝ) (u : α → ℂ) (S : Finset α) :
    principal (perturbed d u) S = (moments d (fun i => Complex.normSq (u i)) 0 S : ℂ) := by
  rw [perturbed,diagonal_expansion,moments,Complex.ofReal_sum]
  refine sum_congr rfl fun W _ => ?_
  erw [rank_one_permanent u (fun j => star (u j))]
  simp [Complex.mul_conj,Complex.ofReal_prod]

def realPer (A : Matrix α α ℂ) : System α := fun S => (principal A S).re

/-- The full nonnegative diagonal case, with no strict positivity requirement. -/
theorem rank_one_convex (hd : ∀ i, 0 ≤ d i) (u : α → ℂ) :
    Convex U (realPer (perturbed d u)) := by
  have he : realPer (perturbed d u) = moments d (fun i => Complex.normSq (u i)) 0 := by
    funext S
    simp [realPer,perturbed_formula]
  rw [he]
  exact moments_convex hd (fun i => Complex.normSq_nonneg _)

theorem rank_one_chain (hd : ∀ i, 0 ≤ d i) (u : α → ℂ)
    (hp : Positive U (realPer (perturbed d u))) {k : ℕ} (hk : 1 ≤ k) (hn : k < U.card) :
    normalized true U (realPer (perturbed d u)) k ≤
      normalized true U (realPer (perturbed d u)) (k+1) :=
  (rank_one_convex hd u).propagate hp hk hn

end Gyires

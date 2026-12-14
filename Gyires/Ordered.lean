import Gyires.Permanent
import Gyires.Strict

/-!
# From Proposition 5.5 to Theorem 5.6

The ordered insertion bound is an explicit hypothesis. There is no
assumption here that it follows from nonnegative two-by-two minors.
-/
open Finset
noncomputable section
namespace Gyires
variable {α : Type*} [LinearOrder α] {T U : Finset α} {a : System α}

def leftInc (a : System α) (T : Finset α) (i : α) :=
  a (T.filter (· ≤ i)) / a (T.filter (· < i))

def rightInc (a : System α) (T : Finset α) (i : α) :=
  a (T.filter (i ≤ ·)) / a (T.filter (i < ·))

def OrderedInsertion (a : System α) (T : Finset α) :=
  ∀ i ∈ T, (leftInc a T i + rightInc a T i)/2 ≤ a T / a (T.erase i)

lemma left_telescope (hp : ∀ S, 0 < a S) (h0 : a ∅ = 1) (T : Finset α) :
    ∏ i ∈ T, leftInc a T i = a T := by
  induction T using Finset.induction_on_max with
  | h0 => simp [h0]
  | step m S hm ih =>
    have hn : m ∉ S := fun h => (hm m h).false
    have h1 : leftInc a (insert m S) m = a (insert m S) / a S := by
      unfold leftInc
      rw [filter_true_of_mem (by
        intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · exact le_rfl
        · exact (hm i hi).le),filter_insert,if_neg (lt_irrefl _),filter_true_of_mem hm]
    have h2 : ∀ i ∈ S, leftInc a (insert m S) i = leftInc a S i := by
      intro i hi
      simp [leftInc, filter_insert, (hm i hi).not_ge, (hm i hi).not_gt]
    rw [prod_insert hn,h1,prod_congr rfl h2,ih,div_mul_cancel₀ _ (hp _).ne']

lemma right_telescope (hp : ∀ S, 0 < a S) (h0 : a ∅ = 1) (T : Finset α) :
    ∏ i ∈ T, rightInc a T i = a T :=
  left_telescope (α := αᵒᵈ) hp h0 T

lemma first_strict {A : Matrix α α ℝ} (ha : ∀ i j, 0 < A i j) (hm : 2 ≤ T.card) :
    ∃ i ∈ T, leftInc (principal A) T i < rightInc (principal A) T i := by
  have he : T.Nonempty := card_pos.mp (by omega)
  let i := T.min' he
  have hi : i ∈ T := min'_mem T he
  have hmin : ∀ j ∈ T, i ≤ j := fun j hj => min'_le T j hj
  have h1 : T.filter (· ≤ i) = {i} := by
    ext j
    simp only [mem_filter,mem_singleton]
    exact ⟨fun ⟨hj,hl⟩ => le_antisymm hl (hmin j hj),fun hj => ⟨hj.symm ▸ hi,hj.le⟩⟩
  have h2 : T.filter (· < i) = ∅ := filter_eq_empty_iff.mpr fun j hj => (hmin j hj).not_gt
  have h3 : T.filter (i < ·) = T.erase i := by
    ext j
    simp only [mem_filter,mem_erase]
    exact ⟨fun ⟨hj,hl⟩ => ⟨hl.ne',hj⟩,fun ⟨hn,hj⟩ => ⟨hj,lt_of_le_of_ne (hmin j hj) (Ne.symm hn)⟩⟩
  refine ⟨i,hi,?_⟩
  rw [leftInc,rightInc,h1,h2,h3,filter_true_of_mem hmin,principal_singleton,principal_empty,
    div_one,lt_div_iff₀ (principal_pos ha _),mul_comm]
  simpa only [insert_erase hi] using strict_add ha (erased_nonempty hm hi) (notMem_erase i T)

lemma mean_square {l r z : ℝ} (hl : 0 < l) (hr : 0 < r) (h : (l+r)/2 ≤ z) :
    l*r ≤ z^2 ∧ (l < r → l*r < z^2) := by
  have he : ((l+r)/2)^2 ≤ z^2 := by gcongr
  exact ⟨by nlinarith [sq_nonneg (r-l)],fun hlt =>
    by nlinarith [sq_pos_of_pos (sub_pos.mpr hlt)]⟩

theorem insertion_strict {A : Matrix α α ℝ} (ha : ∀ i j, 0 < A i j)
    (hm : 2 ≤ T.card) (ho : OrderedInsertion (principal A) T) :
    deletion (principal A) T < (principal A T) ^ (T.card-1) := by
  have hp := principal_pos ha
  let l := leftInc (principal A) T
  let r := rightInc (principal A) T
  let z := fun i => principal A T / principal A (T.erase i)
  have hl (i : α) : 0 < l i := div_pos (hp _) (hp _)
  have hr (i : α) : 0 < r i := div_pos (hp _) (hp _)
  have hz (i : α) : 0 < z i := div_pos (hp _) (hp _)
  obtain ⟨i,hi,hfirst⟩ := first_strict ha hm
  have hlt := prod_lt_prod (s := T) (f := fun j => l j * r j) (g := fun j => z j ^ 2)
    (fun j _ => mul_pos (hl j) (hr j))
    (fun j hj => (mean_square (hl j) (hr j) (ho j hj)).1)
    ⟨i,hi,(mean_square (hl i) (hr i) (ho i hi)).2 hfirst⟩
  unfold l r at hlt
  rw [prod_mul_distrib,left_telescope hp (principal_empty A),right_telescope hp (principal_empty A),
    prod_pow,← sq] at hlt
  have he : principal A T < ∏ i ∈ T, z i := by
    by_contra! hn
    exact hlt.not_ge (pow_le_pow_left₀ (prod_pos (fun j _ => hz j)).le hn _)
  unfold z at he
  rw [prod_div_distrib,prod_const,lt_div_iff₀ (prod_pos (fun j _ => hp _))] at he
  have hpw : principal A T ^ T.card = principal A T * principal A T ^ (T.card-1) := by
    rw [← pow_succ',show T.card-1+1 = T.card by omega]
  rw [hpw,mul_lt_mul_iff_right₀ (hp T)] at he
  exact he

theorem insertion_chain {A : Matrix α α ℝ} (ha : ∀ i j, 0 < A i j)
    (ho : ∀ S ⊆ U, 2 ≤ S.card → OrderedInsertion (principal A) S)
    {k : ℕ} (hk : 1 ≤ k) (hl : k < U.card) :
    normalized true U (principal A) k < normalized true U (principal A) (k+1) :=
  strict_propagation (b := true) (fun _ _ _ => principal_pos ha _)
    (fun T ht hm => insertion_strict ha hm (ho T ht hm)) hk hl

end Gyires

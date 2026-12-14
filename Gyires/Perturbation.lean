import Gyires.RankOne
import Gyires.Entries
import Gyires.Strict
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 8. Scaling, diagonal perturbation and positive definiteness

The analytic perturbation bound below makes the required comparison of
smaller principal permanents an explicit hypothesis. No assertion about
the sign of an arbitrary complex permanent is used implicitly.
-/
open Finset Matrix
open scoped ComplexOrder
noncomputable section
namespace Gyires
variable {α : Type*} [DecidableEq α] {U S : Finset α} {A : Matrix α α ℂ}

def twoSided (A : Matrix α α ℂ) (u v : α → ℂ) : Matrix α α ℂ :=
  fun i j => (u i * v j) * A i j

theorem twoSided_per (A : Matrix α α ℂ) (u v : α → ℂ) (S : Finset α) :
    principal (twoSided A u v) S = (∏ i ∈ S, u i * v i) * principal A S := by
  simp only [principal,permanent,submatrix_apply,twoSided]
  rw [mul_sum]
  refine sum_congr rfl fun π _ => ?_
  rw [prod_mul_distrib,prod_mul_distrib,Equiv.prod_comp π (fun j : ↥S => u j.val),
      ← prod_mul_distrib,prod_subtype S (p := fun i => i ∈ S) (fun _ => Iff.rfl)]

lemma scaling_cancel {f g : System α} (w : α → ℝ) (hw : ∀ i, 0 < w i)
    (hg : ∀ S, g S = (∏ i ∈ S, w i) * f S) :
    ratio g U = ratio f U := by
  unfold ratio deletion
  simp_rw [hg]
  rw [prod_mul_distrib,prod_erase_all,mul_pow,
    mul_div_mul_left _ _ (pow_pos (prod_pos (fun i _ => hw i)) _).ne']

theorem diagonal_invariance (A : Matrix α α ℂ) (v : α → ℂ) (hv : ∀ i, v i ≠ 0) :
    ratio (realPer (twoSided A v (fun i => star (v i)))) U = ratio (realPer A) U := by
  apply scaling_cancel (fun i => Complex.normSq (v i))
    (fun i => Complex.normSq_pos.mpr (hv i))
  intro S
  simp [realPer,twoSided_per,Complex.mul_conj,← Complex.ofReal_prod]

theorem scalar_per (A : Matrix α α ℂ) (m : ℝ) (S : Finset α) :
    realPer (m • A) S = (∏ _i ∈ S, m) * realPer A S := by
  have he : m • A = twoSided A (fun _ => (m:ℂ)) (fun _ => 1) := by
    ext i j
    simp [twoSided,Complex.real_smul]
  rw [he,realPer,twoSided_per]
  simp [realPer,← Complex.ofReal_pow]

theorem scalar_invariance (A : Matrix α α ℂ) {m : ℝ} (hm : 0 < m) :
    ratio (realPer (m • A)) U = ratio (realPer A) U :=
  scaling_cancel (fun _ => m) (fun _ => hm) (scalar_per A m)

def shift (A : Matrix α α ℂ) (d : α → ℝ) (t : ℝ) : Matrix α α ℂ :=
  A + diagonal (fun i => ((t*d i:ℝ):ℂ))

theorem shifted_expansion (A : Matrix α α ℂ) (d : α → ℝ) (t : ℝ) (S : Finset α) :
    realPer (shift A d t) S =
      ∑ W ∈ S.powerset, t ^ (S \ W).card * (realPer A W * ∏ i ∈ S \ W, d i) := by
  rw [realPer,shift,diagonal_expansion,Complex.re_sum]
  apply sum_congr rfl
  intro W _
  rw [← Complex.ofReal_prod,prod_mul_distrib,prod_const]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,realPer]
  ring

variable {d : α → ℝ} {t : ℝ}

lemma realPer_empty (A : Matrix α α ℂ) : realPer A ∅ = 1 := by simp [realPer]

lemma shift_lower (hp : Positive U (realPer A)) (hd : ∀ i, 0 ≤ d i) (ht : 0 ≤ t)
    (hs : S ⊆ U) : realPer A S ≤ realPer (shift A d t) S := by
  rw [shifted_expansion]
  have hn (W) (hw : W ∈ S.powerset) : 0 ≤ realPer A W := by
    rcases eq_empty_or_nonempty W with h|h
    · rw [h,realPer_empty]; exact zero_le_one
    exact (hp W ((mem_powerset.mp hw).trans hs) h).le
  simpa using (single_le_sum (s := S.powerset)
    (f := fun W => t ^ (S \ W).card * (realPer A W * ∏ i ∈ S \ W, d i))
    (fun W hW => mul_nonneg (pow_nonneg ht _) (mul_nonneg (hn W hW)
      (prod_nonneg (fun i _ => hd i)))) (mem_powerset.mpr (Subset.refl S)))

def MinorBound (A : Matrix α α ℂ) (d : α → ℝ) (U : Finset α) : Prop :=
  ∀ W ⊆ U, realPer A W * (∏ i ∈ U \ W, d i) ≤ realPer A U

lemma shift_upper (hb : MinorBound A d U) (ht : 0 ≤ t) :
    realPer (shift A d t) U ≤ (1+t)^U.card * realPer A U := by
  rw [shifted_expansion]
  have he : ∑ W ∈ U.powerset, t ^ (U \ W).card = (1+t)^U.card := by
    simpa using (prod_add (fun _ : α => (1:ℝ)) (fun _ => t) U).symm
  rw [← he,sum_mul]
  exact sum_le_sum fun W hw => mul_le_mul_of_nonneg_left
    (hb W (mem_powerset.mp hw)) (pow_nonneg ht _)

theorem perturbation_ratio (hp : Positive U (realPer A)) (hd : ∀ i, 0 ≤ d i)
    (hb : MinorBound A d U) (ht : 0 ≤ t) (hu : 2 ≤ U.card) :
    ratio (realPer A) U / (1+t)^(U.card*(U.card-1)) ≤ ratio (realPer (shift A d t)) U := by
  have h0 := hp U (Subset.refl U) (card_pos.mp (by omega))
  have h1 := h0.trans_le (shift_lower hp hd ht (Subset.refl U))
  have h2 : deletion (realPer A) U ≤ deletion (realPer (shift A d t)) U :=
    prod_le_prod (fun i hi => (hp _ (erase_subset i U) (erased_nonempty hu hi)).le)
      (fun i _ => shift_lower hp hd ht (erase_subset i U))
  unfold ratio
  rw [div_div,pow_mul,mul_comm (realPer A U ^ _),← mul_pow]
  exact div_le_div₀ ((hp.del (Subset.refl U) hu).le.trans h2) h2 (pow_pos h1 _)
    (pow_le_pow_left₀ h1.le (shift_upper hb ht) _)

lemma one_add_inv {m : ℕ} (hm : 0 < m) : (1 + (m:ℝ)⁻¹)^m < 3 := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hh : 1 + (m:ℝ)⁻¹ ≤ Real.exp ((m:ℝ)⁻¹) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  apply lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) hh m)
  rw [← Real.exp_nat_mul,mul_inv_cancel₀ hm'.ne']
  exact lt_trans Real.exp_one_lt_d9 (by norm_num)

/-- The actual rank-two matrix C from Section 8. -/
def gram2 (a : α → ℂ) (D : ℝ) : Matrix α α ℂ :=
  vecMulVec a (star a) + vecMulVec (fun _ => (D:ℂ)) (star (fun _ => (D:ℂ)))

def diagonal2 (a : α → ℂ) (D : ℝ) (i : α) := Complex.normSq (a i) + D^2

def target (a : α → ℂ) (D m : ℝ) : Matrix α α ℂ :=
  m • gram2 a D + diagonal (fun i => (diagonal2 a D i : ℂ))

omit [DecidableEq α] in
theorem gram2_apply (a : α → ℂ) (D : ℝ) (i j : α) :
    gram2 a D i j = a i * star (a j) + (D:ℂ)^2 := by
  simp [gram2,vecMulVec,sq]

omit [DecidableEq α] in
theorem gram2_psd [Fintype α] (a : α → ℂ) (D : ℝ) : (gram2 a D).PosSemidef :=
  (posSemidef_vecMulVec_self_star a).add (posSemidef_vecMulVec_self_star _)

omit [DecidableEq α] in
lemma diagonal2_pos (a : α → ℂ) {D : ℝ} (hD : 0 < D) (i : α) : 0 < diagonal2 a D i :=
  add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (by positivity)

theorem target_pd [Fintype α] (a : α → ℂ) {D m : ℝ} (hD : 0 < D) (hm : 0 ≤ m) :
    (target a D m).PosDef := by
  rw [target,add_comm]
  exact (PosDef.diagonal (fun i => Complex.zero_lt_real.mpr (diagonal2_pos a hD i))).add_posSemidef
    ((gram2_psd a D).smul hm)

theorem order350_pd (a : Fin 350 → ℂ) :
    (target a (10^8) 122150).PosDef := target_pd a (by norm_num) (by norm_num)

lemma target_shift (a : α → ℂ) (D : ℝ) {m : ℝ} (hm : 0 < m) :
    target a D m = m • shift (gram2 a D) (diagonal2 a D) m⁻¹ := by
  unfold target shift
  rw [smul_add]
  congr 1
  ext i j
  by_cases h : i = j
  · subst j
    simp [Complex.real_smul,← Complex.ofReal_mul, mul_inv_cancel_left₀ hm.ne']
  · simp [Matrix.diagonal_apply_ne _ h]

/-- Conditional last step. Both outstanding hypotheses on the Gram permanents
    and the numeric lower bound are explicit in the type. -/
theorem transfer_to_target (a : α → ℂ) {D : ℝ} (hD : 0 < D)
    (hu : 2 ≤ U.card) (hp : Positive U (realPer (gram2 a D)))
    (hb : MinorBound (gram2 a D) (diagonal2 a D) U)
    (hc : 106 < ratio (realPer (gram2 a D)) U) :
    let m := U.card * (U.card-1)
    let f := realPer (target a D m)
    106/3 < ratio f U ∧ ¬ Convex U f ∧ normalized true U f U.card < normalized true U f (U.card-1) := by
  let m := U.card * (U.card-1)
  have hm : 0 < m := Nat.mul_pos (by omega) (by omega)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hd : ∀ i, 0 ≤ diagonal2 a D i := fun i => (diagonal2_pos a hD i).le
  have ht : 0 ≤ (m:ℝ)⁻¹ := by positivity
  have h1 : 106/3 < ratio (realPer (target a D m)) U := by
    rw [target_shift a D hm',scalar_invariance _ hm']
    apply lt_of_lt_of_le _ (perturbation_ratio hp hd hb ht hu)
    apply (div_lt_div_iff₀ (by norm_num : (0:ℝ) < 3) (by positivity)).mpr
    change 106 * (1 + (m:ℝ)⁻¹)^m < _
    linarith only [one_add_inv hm,hc]
  have h2 : Positive U (realPer (target a D m)) := by
    intro S hs he
    rw [target_shift a D hm',scalar_per]
    exact mul_pos (prod_pos fun _ _ => hm') ((hp S hs he).trans_le (shift_lower hp hd ht hs))
  exact ⟨h1,fails_both h2 hu (lt_trans (by norm_num : (1:ℝ) < 106/3) h1)⟩

end Gyires

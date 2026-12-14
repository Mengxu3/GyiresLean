import Gyires.Correlation
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Trace Jensen inequality for a compression, with its equality case. -/
open Finset Matrix
open scoped ComplexOrder
noncomputable section
namespace Gyires.Spectral
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {A : Matrix α α ℂ} {B : Matrix β β ℂ}

def basis (h : A.IsHermitian) : Matrix α α ℂ := h.eigenvectorUnitary
def diagR (x : α → ℝ) : Matrix α α ℂ := diagonal (fun i => (x i:ℂ))
def calcMat (h : A.IsHermitian) (φ : ℝ → ℝ) :=
  basis h * diagR (φ ∘ h.eigenvalues) * (basis h)ᴴ
def sp (h : A.IsHermitian) (φ : ℝ → ℝ) := ∑ i, φ (h.eigenvalues i)

lemma uu (h : A.IsHermitian) : basis h * (basis h)ᴴ = 1 :=
  unitary.coe_mul_star_self h.eigenvectorUnitary
lemma us (h : A.IsHermitian) : (basis h)ᴴ * basis h = 1 :=
  unitary.coe_star_mul_self h.eigenvectorUnitary

lemma via_basis (h : A.IsHermitian) :
    basis h * diagR h.eigenvalues * (basis h)ᴴ = A := h.spectral_theorem.symm

lemma trace_calc (h : A.IsHermitian) (φ : ℝ → ℝ) :
    (calcMat h φ).trace.re = sp h φ := by
  rw [calcMat,trace_mul_cycle,us,Matrix.one_mul,diagR,trace_diagonal]
  simp [sp]

omit [Fintype β] [DecidableEq β] in
lemma diag_weight (V : Matrix β α ℂ) (x : α → ℝ) (i : β) :
    (V * diagR x * Vᴴ) i i = ((∑ j, Complex.normSq (V i j) * x j : ℝ):ℂ) := by
  rw [Matrix.mul_apply,Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [diagR,mul_diagonal,conjTranspose_apply,Complex.ofReal_mul,← Complex.mul_conj,Complex.star_def]
  ring

omit [Fintype β] in
lemma row_mass (V : Matrix β α ℂ) (hv : V * Vᴴ = 1) (i : β) :
    ∑ j, Complex.normSq (V i j) = 1 := by
  have he := diag_weight V (fun _ => 1) i
  simpa [diagR,hv] using (congrArg Complex.re he).symm

lemma compress_formula (ha : A.IsHermitian) (hb : B.IsHermitian)
    (J : Matrix β α ℂ) (x : α → ℝ) :
    let V := (basis hb)ᴴ * J * basis ha
    V * diagR x * Vᴴ =
    (basis hb)ᴴ * (J * (basis ha * diagR x * (basis ha)ᴴ) * Jᴴ) * basis hb := by
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

lemma compression (ha : A.IsHermitian) (hb : B.IsHermitian)
    (J : Matrix β α ℂ) (hj : J * Jᴴ = 1) (he : J * A * Jᴴ = B)
    {s : Set ℝ} {φ : ℝ → ℝ} (hc : ConcaveOn ℝ s φ) (hm : ∀ i, ha.eigenvalues i ∈ s) :
    (J * calcMat ha φ * Jᴴ).trace.re ≤ sp hb φ ∧
    (StrictConcaveOn ℝ s φ → (J * calcMat ha φ * Jᴴ).trace.re = sp hb φ →
      J * A = B * J) := by
  let V := (basis hb)ᴴ * J * basis ha
  have hv : V * Vᴴ = 1 := by
    unfold V
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      ← Matrix.mul_assoc _ (basis ha)ᴴ,Matrix.mul_assoc _ (basis ha),uu,Matrix.mul_one,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ J,hj,Matrix.mul_one,us]
  have hd : V * diagR ha.eigenvalues * Vᴴ = diagR hb.eigenvalues := by
    rw [show V = _ from rfl,compress_formula,via_basis,he]
    exact hb.star_mul_self_mul_eq_diagonal
  have hx (i : β) : ∑ j, Complex.normSq (V i j) • ha.eigenvalues j = hb.eigenvalues i := by
    have h := diag_weight V ha.eigenvalues i
    rw [hd,diagR,diagonal_apply_eq,Complex.ofReal_inj] at h
    exact h.symm
  have ht : (J * calcMat ha φ * Jᴴ).trace.re =
      ∑ i, ∑ j, Complex.normSq (V i j) • φ (ha.eigenvalues j) := by
    have h : (V * diagR (φ ∘ ha.eigenvalues) * Vᴴ).trace =
        (J * calcMat ha φ * Jᴴ).trace := by
      rw [compress_formula ha hb J _,trace_mul_cycle,uu,Matrix.one_mul]; rfl
    rw [← h,trace,Complex.re_sum]
    exact sum_congr rfl fun i _ => by rw [diag_apply,diag_weight,Complex.ofReal_re]; rfl
  rw [ht]
  have hi (i : β) (_ : i ∈ univ) :
      ∑ j, Complex.normSq (V i j) • φ (ha.eigenvalues j) ≤ φ (hb.eigenvalues i) := by
    rw [← hx i]
    exact hc.le_map_sum (fun j _ => Complex.normSq_nonneg _) (row_mass V hv i) (fun _ _ => hm _)
  refine ⟨sum_le_sum hi,?_⟩
  intro hsc hEq
  have hV : V * diagR ha.eigenvalues = diagR hb.eigenvalues * V := by
    ext i j
    rw [diagR,diagR,mul_diagonal,diagonal_mul]
    by_cases hz : V i j = 0
    · simp [hz]
    have hh := ((sum_eq_sum_iff_of_le hi).mp hEq i (mem_univ i)).symm
    rw [← hx i] at hh
    have he' := (hsc.map_sum_eq_iff' (p := ha.eigenvalues) (w := fun j => Complex.normSq (V i j))
      (fun _ _ => Complex.normSq_nonneg _) (row_mass V hv i) (fun _ _ => hm _)).mp hh j
      (mem_univ _) (mt Complex.normSq_eq_zero.mp hz)
    rw [hx] at he'
    rw [he',mul_comm]
  have ht' := congrArg (fun M => basis hb * M * (basis ha)ᴴ) hV
  dsimp only [V] at ht'
  simp only [← Matrix.mul_assoc,uu,Matrix.one_mul] at ht'
  rw [Matrix.mul_assoc _ (basis ha),Matrix.mul_assoc J,via_basis,
    Matrix.mul_assoc _ (basis ha),uu,Matrix.mul_one,via_basis] at ht'
  exact ht'

def pick (e : β → α) : Matrix β α ℂ := (1 : Matrix α α ℂ).submatrix e id

omit [Fintype β] [DecidableEq β] in
lemma pick_mul (e : β → α) (M : Matrix α α ℂ) :
    pick e * M = M.submatrix e id := by
  ext i j
  simp [pick,Matrix.mul_apply,Matrix.one_apply]

omit [Fintype β] [DecidableEq β] in
lemma pick_both (e : β → α) (M : Matrix α α ℂ) :
    pick e * M * (pick e)ᴴ = M.submatrix e e := by
  rw [pick_mul]
  ext i j
  simp [pick,Matrix.mul_apply,Matrix.one_apply]


omit [Fintype β] in
lemma pick_unit (e : β → α) (he : Function.Injective e) : pick e * (pick e)ᴴ = 1 := by
  simpa [submatrix_one e he] using pick_both e (1 : Matrix α α ℂ)

lemma pd_sub (h : A.PosDef) (e : β → α) (he : Function.Injective e) :
    (A.submatrix e e).PosDef := by
  rw [← pick_both]
  apply h.mul_mul_conjTranspose_same
  intro x y hxy
  have hh := congrArg (fun v => v ᵥ* (pick e)ᴴ) hxy
  simpa only [vecMul_vecMul,pick_unit e he,vecMul_one] using hh

def sub (A : Matrix α α ℂ) (T : Finset α) :=
  A.submatrix (fun a : ↥T => a.val) (fun a : ↥T => a.val)

def spectrum (h : A.IsHermitian) (φ : ℝ → ℝ) (T : Finset α) :=
  sp (h.submatrix (fun a : ↥T => a.val)) φ

def DiagOn (A : Matrix α α ℂ) (T : Finset α) :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → A i j = 0

omit [Fintype α] in
lemma trace_erase {T : Finset α} (M : Matrix ↥T ↥T ℂ) {i : α} (hi : i ∈ T) :
    let e := fun a : ↥(T.erase i) => (⟨a.val,(mem_erase.mp a.property).2⟩ : ↥T)
    (M.submatrix e e).trace.re = M.trace.re - (M ⟨i,hi⟩ ⟨i,hi⟩).re := by
  intro e
  rw [trace,trace,Complex.re_sum,Complex.re_sum,
    show (M ⟨i,hi⟩ ⟨i,hi⟩).re = (M.diag ⟨i,hi⟩).re from rfl,
    ← sum_erase_eq_sub (f := fun a => (M.diag a).re) (mem_univ (⟨i,hi⟩ : ↥T))]
  refine sum_bij' (fun a _ => e a) (fun b hb => ⟨b.val,mem_erase.mpr ⟨?_,b.property⟩⟩)
    ?_ ?_ ?_ ?_ ?_
  all_goals first
    | exact fun he => (mem_erase.mp hb).1 (Subtype.ext he)
    | intro a _; exact mem_erase.mpr ⟨fun he => (mem_erase.mp a.property).1
        (congrArg Subtype.val he),mem_univ _⟩
    | intros; exact mem_univ _
    | intros; rfl

omit [Fintype α] in
lemma local_trace (h : A.IsHermitian) (T : Finset α)
    {s : Set ℝ} {φ : ℝ → ℝ} (hc : ConcaveOn ℝ s φ)
    (hm : ∀ i, (h.submatrix (fun a : ↥T => a.val)).eigenvalues i ∈ s) :
    let x := spectrum h φ
    ((T.card:ℝ) - 1)*x T ≤ ∑ i ∈ T, x (T.erase i) ∧
    (StrictConcaveOn ℝ s φ → ((T.card:ℝ)-1)*x T = ∑ i ∈ T, x (T.erase i) → DiagOn A T) := by
  intro x
  let hT : (sub A T).IsHermitian := h.submatrix _
  let M := calcMat hT φ
  have step (i : ↥T) :
      x T - (M i i).re ≤ x (T.erase i.val) ∧
      (StrictConcaveOn ℝ s φ → x T - (M i i).re = x (T.erase i.val) →
        ∀ j ∈ T, j ≠ i.val → A j i.val = 0) := by
    let e := fun a : ↥(T.erase i.val) => (⟨a.val,(mem_erase.mp a.property).2⟩ : ↥T)
    have he : Function.Injective e := fun _ _ hh => Subtype.ext (congrArg (fun a : ↥T => a.val) hh)
    have hh := compression hT (hT.submatrix e) _ (pick_unit e he) (pick_both e _) hc hm
    have he' : (pick e * M * (pick e)ᴴ).trace.re = x T - (M i i).re := by
      rw [pick_both,trace_erase M i.property]
      exact congrArg (fun r => r - (M i i).re) (trace_calc hT φ)
    rw [he'] at hh
    refine ⟨hh.1,?_⟩
    intro hsc heq j hj hn
    have hw := hh.2 hsc heq
    rw [pick_mul] at hw
    let b : ↥(T.erase i.val) := ⟨j,mem_erase.mpr ⟨hn,hj⟩⟩
    change ((sub A T).submatrix e id) b i = 0
    rw [hw,Matrix.mul_apply]
    refine sum_eq_zero fun a _ => ?_
    have hn' : e a ≠ i := fun eq => (mem_erase.mp a.property).1 (congrArg Subtype.val eq)
    simp [pick,hn']
  have he : ∑ i : ↥T, (x T - (M i i).re) = ((T.card:ℝ)-1)*x T := by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,← Complex.re_sum]
    change _ - M.trace.re = _
    rw [show M.trace.re = x T from trace_calc hT φ]
    ring
  rw [← he,sum_subtype T (p := fun j => j ∈ T) (fun _ => Iff.rfl)
    (fun i => x (T.erase i))]
  have hi (i : ↥T) (_ : i ∈ univ) := (step i).1
  refine ⟨sum_le_sum hi,?_⟩
  intro hsc heq j hj i hi' hn
  exact (step ⟨i,hi'⟩).2 hsc ((sum_eq_sum_iff_of_le hi).mp heq _ (mem_univ _)) j hj hn

end Gyires.Spectral

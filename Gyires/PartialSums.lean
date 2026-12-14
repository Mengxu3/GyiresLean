import Gyires.Weak

/-! # Extremal partial sums, with no choice of tie breaking -/
open Finset
noncomputable section
namespace Gyires
variable {α : Type*} {I : Finset α} {x y : α → ℝ}

/-- Sum of the r largest entries. -/
def topSum (I : Finset α) (x : α → ℝ) (r : ℕ) (hr : r ≤ I.card) :=
  (I.powersetCard r).sup' (powersetCard_nonempty.mpr hr) (fun S => ∑ i ∈ S, x i)

/-- Sum of the r smallest entries. -/
def bottomSum (I : Finset α) (x : α → ℝ) (r : ℕ) (hr : r ≤ I.card) :=
  (I.powersetCard r).inf' (powersetCard_nonempty.mpr hr) (fun S => ∑ i ∈ S, x i)

theorem weak_iff_top : Weak I x y ↔ ∀ r (hr : r ≤ I.card),
    topSum I x r hr ≤ topSum I y r hr := by
  constructor
  · intro h r hr
    apply sup'_le
    intro S hS
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
    obtain ⟨T,ht,he,hl⟩ := h S hs
    exact le_sup'_of_le _ (mem_powersetCard.mpr ⟨ht,he.trans hc⟩) hl
  · intro h S hs
    have hc := card_le_card hs
    have hh := powersetCard_nonempty.mpr hc
    obtain ⟨T,ht,he⟩ := exists_mem_eq_sup' hh (fun W => ∑ j ∈ W, y j)
    obtain ⟨ht,hc'⟩ := mem_powersetCard.mp ht
    refine ⟨T,ht,hc',?_⟩
    exact (le_sup' (fun W => ∑ j ∈ W, x j) (mem_powersetCard.mpr ⟨hs,rfl⟩)).trans
      ((h _ hc).trans_eq he)

theorem super_iff_bottom : Super I x y ↔ ∀ r (hr : r ≤ I.card),
    bottomSum I y r hr ≤ bottomSum I x r hr := by
  rw [super_iff]
  constructor
  · intro h r hr
    apply le_inf'
    intro S hS
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
    obtain ⟨T,ht,he,hl⟩ := h S hs
    exact inf'_le_of_le _ (mem_powersetCard.mpr ⟨ht,he.trans hc⟩) hl
  · intro h S hs
    have hc := card_le_card hs
    have hh := powersetCard_nonempty.mpr hc
    obtain ⟨T,ht,he⟩ := exists_mem_eq_inf' hh (fun W => ∑ j ∈ W, y j)
    obtain ⟨ht,hc'⟩ := mem_powersetCard.mp ht
    refine ⟨T,ht,hc',?_⟩
    exact he.symm.le.trans ((h _ hc).trans
      (inf'_le (fun W => ∑ j ∈ W, x j) (mem_powersetCard.mpr ⟨hs,rfl⟩)))

end Gyires

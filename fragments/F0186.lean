-- Excerpt of grh-compact New/Rows/LineCoordinates.lean:136 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.LineCoordinates

noncomputable section
open Finset Complex ComplexOrder Equiv Fintype PolyRep Ideal Matrix MvPolynomial LevelPlaces Sum
  WeilData Matrix.Module
namespace Data
variable {P} (D : Data P) (ϑ : D.TameChar) (j : D.LiftIndex) (h : ℕ)
variable {D}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_card_detIndex_add_bigCharExp τ : Fintype.card (DetIndex j τ) + bigCharExp j = D.w j τ := by
    open Finset in simp [← sum_range]; zify; rw [Finset.sum_congr rfl, sum_range_sub'
  fun l ↦ D.rowParameter τ (l - 1) + l ⊔ 1] <;> grind [rowParameter, reducedHalfGap, auxPair]

end Data
end

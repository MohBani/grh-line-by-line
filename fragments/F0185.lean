-- Excerpt of grh-compact New/Rows/LineCoordinates.lean:189 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.LineCoordinates

noncomputable section
open Finset Complex ComplexOrder Equiv Fintype PolyRep Ideal Matrix MvPolynomial LevelPlaces Sum
  WeilData Matrix.Module
namespace Data
variable {P} (D : Data P) (ϑ : D.TameChar) (j : D.LiftIndex) (h : ℕ)
variable {D}
attribute [local grind .] reducedHalfGap auxPair rowParameter
attribute [local simp↓] card_rowIndex detRows Matrix.mul_apply inclMatrix ite_apply

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_card_detIndex τ : card (DetIndex j τ) = (range (card (BigIndex j))).sum
  ((untwistedAuxPair j).colsPlus τ) ∧ card (DetIndex j τ) ≤ D.b₁ + D.b₂ + D.h + D.m * D.h :=
  ⟨by simp [← sum_range]; rw [eq_comm, eventually_constant_sum (N := D.posRank j + 1),
  sum_range_succ] <;> grind, by grind [card_detIndex_add_bigCharExp j τ, mul_le_mul_left j.2.2 D.h]⟩

end Data
end

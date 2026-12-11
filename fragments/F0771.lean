-- Excerpt of grh-compact New/Exchange/GridParameters.lean:108 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.GridParameters

noncomputable section
namespace Data
open Fintype Function Finset BlockIndex
variable {j : ℕ} {P} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)
variable {z o i}
attribute [local grind] Bool rowParameter sum_range_zero sum_range_succ
attribute [local grind norm] ite_mul card_gridIndex

lemma excerpt_w_add_gap_le a b (h : a < b) : D.w a τ + ite (a + 1 < b) 2 1 * D.h ≤ D.w b τ := by
  induction h <;> grind [w]

end Data
end

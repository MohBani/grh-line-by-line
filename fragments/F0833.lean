-- Excerpt of grh-compact New/Exchange/GridParameters.lean:105 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.GridParameters

noncomputable section
namespace Data
open Fintype Function Finset BlockIndex
variable {j : ℕ} {P} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)
variable {z o i}
attribute [local grind] Bool rowParameter sum_range_zero sum_range_succ
attribute [local grind norm] ite_mul card_gridIndex

lemma excerpt_card_gridIndex_mod_two z i j : card (D.GridIndex z i j) % 2 = ite z 0 ((i + j + 1) % 2) := by
  induction i <;> induction j <;> grind

end Data
end

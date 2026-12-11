-- Excerpt of grh-compact New/Exchange/GridParameters.lean:81 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.GridParameters

noncomputable section
namespace Data
open Fintype Function Finset BlockIndex
variable {j : ℕ} {P} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)
variable {z o i}
attribute [local grind] Bool rowParameter sum_range_zero sum_range_succ

lemma excerpt_card_neg_gridSigns z i j : negCount (D.gridSigns z 0 i j) = (D.m - j + z.toNat) / 2 := by
  rw [card_neg_gridSigns_eq_sum]; trans (D.r + z.toNat + 1 - D.k - j) / 2; induction D.r + _
  repeat grind [entrySign_eq, units_ne_neg_self]

end Data
end

-- Excerpt of grh-compact New/Exchange/CostOfSquares.lean:28 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.CostOfSquares

namespace Data
open Finset Fintype Modulus MulChar
variable {P} {D : Data P} {n n' N : ℕ} {c c' : D.MFoldTwist → ℂ}

lemma excerpt_card_𝔪 e ϑ : card (D.𝔪 ϑ e).ResRing = (∏ i, (D.chosen i).q) ^ e * ϑ.levelNorm := by
  erw [LevelPlaces.card_levelModulus_resRing, prod_coe_sort, levelPlaces]

end Data

-- Excerpt of grh-compact New/Exchange/GridParameters.lean:70 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.GridParameters

noncomputable section
namespace Data
open Fintype Function Finset BlockIndex
variable {j : ℕ} {P} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)
variable {z o i}

lemma excerpt_card_gridIndex : card (D.GridIndex z i j) =
  D.r + z.toNat + i * (D.t + z.toNat) + j * (D.t - z.toNat) := by simp [card_congr D.gridBlockEquiv]

end Data
end

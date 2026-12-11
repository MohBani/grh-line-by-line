-- Excerpt of grh-compact New/Exchange/GridParameters.lean:86 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.GridParameters

noncomputable section
namespace Data
open Fintype Function Finset BlockIndex
variable {j : ℕ} {P} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)
variable {z o i}
attribute [local grind] Bool rowParameter sum_range_zero sum_range_succ

lemma excerpt_gridSigns_zero : D.gridSigns true 0 0 0 = Sum.elim (D.signsY 0) 1 :=
  funext <| Sum.rec (by tauto) fun _ ↦ Even.neg_one_pow (by erw [Fin.val_natAdd]; grind)

end Data
end

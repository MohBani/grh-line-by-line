-- Excerpt of grh-compact New/Exchange/GridParameters.lean:99 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.GridParameters

noncomputable section
namespace Data
open Fintype Function Finset BlockIndex
variable {j : ℕ} {P} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)
variable {z o i}
attribute [local grind] Bool rowParameter sum_range_zero sum_range_succ

lemma excerpt_gridDiagEquiv_spec (h : j ≤ D.m) :
  Sum.elim (D.gridSigns false 0 j j) (fun _ ↦ (-1) ^ j) ∘ (D.gridDiagEquiv j).symm =
  D.gridSigns true 0 j j := by cases j; use D.gridSigns_zero.symm; grind [gridDiagEquiv]

end Data
end

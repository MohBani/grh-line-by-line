-- Excerpt of grh-compact New/Exchange/GridMove.lean:129 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.GridMove

noncomputable section
open BigOperators Finset Fintype Function Matrix
variable {P} {D' : Data P} (ϑ : D'.MFoldTwist) {ϑ' : D'.MFoldTwist} (g :
  ∀ p, GL (D'.NodeIndex p) (Data.gridModulus ϑ').ResRing) (n : ℕ)
namespace Data
variable {D : Data P} {ϑ : D.MFoldTwist} (S : EdgeTuple ϑ) (z : Bool) {j} (ϑ₁ : D.MFoldTwist) (w :
  Finset (Node × Node))

lemma excerpt_edgeCharProd_mul g' : edgeCharProd (g * g') w =
  edgeCharProd g w * edgeCharProd g' w := by simp [edgeCharProd, field]

end Data
end

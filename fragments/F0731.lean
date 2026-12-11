-- Excerpt of grh-compact New/Exchange/GridMove.lean:213 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.GridMove

noncomputable section
open BigOperators Finset Fintype Function Matrix
variable {P} {D' : Data P} (ϑ : D'.MFoldTwist) {ϑ' : D'.MFoldTwist} (g :
  ∀ p, GL (D'.NodeIndex p) (Data.gridModulus ϑ').ResRing) (n : ℕ)
namespace Data
variable {D : Data P} {ϑ : D.MFoldTwist} (S : EdgeTuple ϑ) (z : Bool) {j} (ϑ₁ : D.MFoldTwist) (w :
  Finset (Node × Node))
variable (S' : EdgeTuple ϑ) (z : Bool) (b a b' : ℕ) {j : ℕ}

instance excerpt_isStd_gridSpace {z i} : (D.gridSpace 0 z i D.m).IsStd := by cases z <;> cases i <;> first
  | apply isStd_spaceY | exact D.m_eq_two_mul_varrho_add_two ▸ isStd_signedSpace (gridSigns_eq_one _
    D.m_eq_two_mul_varrho_add_two.le)

end Data
end

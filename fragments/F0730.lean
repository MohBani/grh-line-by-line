-- Excerpt of grh-compact New/Exchange/GridModuli.lean:128 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.GridModuli

variable {E r n} [Field E] [CMType E] [Fintype r] [Fintype n] {O : AuxPair E r n} {w}
  (hw : _ ≠ w) (hS : w ∉ O.places.conjClosure) {P} (D : Data P) (j :
  D.LiftIndex) {c : ℕ} [NeZero c] (ϑ : D.MFoldTwist)
namespace Data
variable {D}
attribute [local grind .] card_rowIndex auxPair orderW signsW rowParameter Fintype.card_fin
  Fintype.card_sum units_ne_neg_self
attribute [local simp] kernelWeight paramW_lt_iff vacuumWeight staircaseWeight
variable {j}

lemma excerpt_gridModulus_one_ideal : (gridModulus 1).ideal = .span {D.gridLevelGen} :=
  D.ideal_untwistedModulus_eq_span ▸ by rfl'

end Data

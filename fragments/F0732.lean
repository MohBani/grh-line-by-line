-- Excerpt of grh-compact New/Exchange/GridModuli.lean:102 at commit 72fead1, modified as described in REFERENCE.md.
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

lemma excerpt_places_modulus_eq_union ϑ : (D.𝔪 ϑ c).places =
  {w | D.IsChosen w} ∪ ϑ.Q := by simp [places_levelModulus, levelPlaces, range_chosen]

end Data

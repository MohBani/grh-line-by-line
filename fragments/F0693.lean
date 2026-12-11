-- Excerpt of grh-compact New/Filling/LatticeChart.lean:77 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.LatticeChart

namespace Filling
attribute [local simp] IsIntMatrix Matrix.diagonal Matrix.mul_apply middleBaseChange ite_mem
variable {E} [Field E] [CMType E] {𝔰} (S :
  Filling E 𝔰) {k}

lemma excerpt_card_resField_eq_levelPrime i (w : S.chosenPlaces i) : .card (ResField w.1) =
  S.levelPrime i := by grind [card_ResField, chosenPlaces_q]

end Filling

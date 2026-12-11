-- Excerpt of grh-compact New/Data/ChosenPlaceLevels.lean:67 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.ChosenPlaceLevels

noncomputable section
variable {P} {D : Data P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n] {K :
  Subgroup (Gf D.E n)}
namespace Data

lemma excerpt_classAut_eq_bot_of_le_chosenLevel (hK : K ≤ chosenLevel) (h : Fintype.card n ≤ 2 * D.n D.m) :
  ∀ g, classAut stdRatPoints K g = ⊥ := classAut_eq_bot D.isConjApart_chosen.1
  (by grw [prod_q_chosenPlace, h, finrank_eq_two_mul_card_infinitePlace,
  pow_mul]; gcongr; use D.nat_lt_of_hasLogBound) hK

end Data
end

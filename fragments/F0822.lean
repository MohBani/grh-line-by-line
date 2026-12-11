-- Excerpt of grh-compact New/Exchange/GridModuli.lean:35 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.GridModuli

variable {E r n} [Field E] [CMType E] [Fintype r] [Fintype n] {O : AuxPair E r n} {w}
  (hw : _ ≠ w) (hS : w ∉ O.places.conjClosure) {P} (D : Data P) (j :
  D.LiftIndex) {c : ℕ} [NeZero c] (ϑ : D.MFoldTwist)
namespace Data

lemma excerpt_nStar_bounds : 2 * D.r ≤ D.b ∧ 300 * nStar D + D.t ≤ D.h₂ ∧ 0 < nStar D :=
  ⟨D.le_of_hasLogBound, D.nat_le_of_hasLogBound, D.nat_le_of_hasLogBound⟩

end Data

-- Excerpt of grh-compact New/Exchange/AlgebraicPartDefs.lean:20 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.AlgebraicPartDefs

open Finset PolyRep Matrix MvPolynomial Space
attribute [local grind] Data.auxPair Data.signsW mem_attachFin Fintype.card_subtype
  units_ne_neg_self
variable {P} (D : Data P) (j : D.LiftIndex) {E n : Type} [Field E] [CMType E] [Fintype n]

lemma Data.excerpt_card_Y_le {j} (hj : j ≤ D.m) :
    Fintype.card (D.Y j) ≤ D.n D.m := by simp [n]; grw [hj]; grind

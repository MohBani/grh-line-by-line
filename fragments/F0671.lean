-- Excerpt of grh-compact New/Exchange/AlgebraicPartDefs.lean:40 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.AlgebraicPartDefs

open Finset PolyRep Matrix MvPolynomial Space
attribute [local grind] Data.auxPair Data.signsW mem_attachFin Fintype.card_subtype
  units_ne_neg_self
variable {P} (D : Data P) (j : D.LiftIndex) {E n : Type} [Field E] [CMType E] [Fintype n]

lemma Data.excerpt_card_V : Fintype.card (D.RowIndex ⊕ Fin D.t) = D.r + D.t := by simp [↓card_rowIndex]

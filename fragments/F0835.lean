-- Excerpt of grh-compact New/Exchange/AlgebraicPartDefs.lean:53 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.AlgebraicPartDefs

open Finset PolyRep Matrix MvPolynomial Space
attribute [local grind] Data.auxPair Data.signsW mem_attachFin Fintype.card_subtype
  units_ne_neg_self
variable {P} (D : Data P) (j : D.LiftIndex) {E n : Type} [Field E] [CMType E] [Fintype n]

lemma Data.excerpt_card_neg_signsW : negCount (D.signsW j) =
  D.m - j := by grind [negCount, D.card_filter_basisNumber (D.posRank j) D.r]

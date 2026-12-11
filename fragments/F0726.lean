-- Excerpt of grh-compact New/Exchange/AlgebraicPartDefs.lean:49 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.AlgebraicPartDefs

open Finset PolyRep Matrix MvPolynomial Space
attribute [local grind] Data.auxPair Data.signsW mem_attachFin Fintype.card_subtype
  units_ne_neg_self
variable {P} (D : Data P) (j : D.LiftIndex) {E n : Type} [Field E] [CMType E] [Fintype n]

lemma Data.excerpt_paramW_lt_iff τ {a b} : D.paramW τ a < D.paramW τ b ↔
  D.basisNumber b < D.basisNumber a := by simp [paramW, (varsigma_strictAnti ..).lt_iff_gt]

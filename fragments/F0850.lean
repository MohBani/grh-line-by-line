-- Excerpt of grh-compact New/Exchange/AlgebraicPartDefs.lean:42 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.AlgebraicPartDefs

open Finset PolyRep Matrix MvPolynomial Space
attribute [local grind] Data.auxPair Data.signsW mem_attachFin Fintype.card_subtype
  units_ne_neg_self
variable {P} (D : Data P) (j : D.LiftIndex) {E n : Type} [Field E] [CMType E] [Fintype n]

lemma Data.excerpt_card_filter_basisNumber {q} [DecidablePred q] a b (hq : ∀ x, q x ↔
  ↑(D.basisNumber x) ∈ Ico a b) (h : b ≤ D.r) :
  #{x | q x} = b - a := by rw [← Nat.card_Ico, card_equiv D.basisNumber _, card_attachFin] <;> grind

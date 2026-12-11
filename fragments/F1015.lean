-- Excerpt of grh-compact New/Exchange/AlgebraicPartDefs.lean:101 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.AlgebraicPartDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

open Finset PolyRep Matrix MvPolynomial Space
attribute [-grind] Data.m_even
attribute [local grind] Data.auxPair Data.signsW mem_attachFin Fintype.card_subtype
  units_ne_neg_self
variable {P} (D : Data P) (j : D.LiftIndex) {E n : Type} [Field E] [CMType E] [Fintype n]

/-- The data `AuxPair` attached to X: W is the definite line I_1, and the weight has one row of
length dg τ at each τ. -/
noncomputable abbrev LValueData.excerpt_auxPair (X : LValueData E n) := AuxPair.mk _ 1 (stdSpace ..)
    (@chosenIndexEmb n (Fintype.card_pos_iff.1 X.one_lt_card.le)) 0 (Pi.single 1 <|
  X.jetDeg ·) 0 _ _ _ X.hasWeight X.unramified X.one_lt_card

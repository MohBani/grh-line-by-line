-- Excerpt of grh-compact New/Exchange/AlgebraicPartDefs.lean:146 at commit 72fead1, modified as described in REFERENCE.md.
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
variable [WeilData E] (X : LValueData E n) (x : GInf E X.auxPair.signs) {D : Data P} (p :
  @Data.Pair P D)
attribute [local simp] Kernel.ω_ω LValueData.kernelValue AuxPair.κ detPow mixedWeight weylRep
  rep_apply_apply

/-- The principal level on the finite adelic U(1) at the chosen places indexed by M: integral
elements with reduction 1 at each of these places. -/
noncomputable abbrev LValueData.excerpt_chosenLevel := levelOf (n := Unit) X.chosenPlace ⊥

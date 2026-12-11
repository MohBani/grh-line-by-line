-- Excerpt of grh-compact New/Exchange/AlgebraicPartDefs.lean:132 at commit 72fead1, modified as described in REFERENCE.md.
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

omit [WeilData E] in
@[simp] lemma LValueData.excerpt_conjWeylRep_eq_one :
  conjWeylRep X.auxPair.κ 0 x = 1 := by simp_all [conjWeylRep, schur_eq_one]

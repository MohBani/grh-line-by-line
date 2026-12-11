-- Excerpt of grh-compact New/Exchange/AlgebraicPartDefs.lean:117 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.AlgebraicPartDefs

open Finset PolyRep Matrix MvPolynomial Space
attribute [local grind] Data.auxPair Data.signsW mem_attachFin Fintype.card_subtype
  units_ne_neg_self
variable {P} (D : Data P) (j : D.LiftIndex) {E n : Type} [Field E] [CMType E] [Fintype n]
variable [WeilData E] (X : LValueData E n) (x : GInf E X.auxPair.signs) {D : Data P} (p :
  @Data.Pair P D)
attribute [local simp] Kernel.ω_ω LValueData.kernelValue AuxPair.κ detPow mixedWeight weylRep
  rep_apply_apply
omit [WeilData E] in

lemma LValueData.excerpt_isLiftWeight : IsLiftWeight Unit n X.auxPair.κ
  (-X.jetDeg ·) 0 := by simp_all [IsLiftWeight, FitsRanks, X.one_lt_card, le_of_lt, ne_of_gt]; rfl

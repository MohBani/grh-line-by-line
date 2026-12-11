-- Excerpt of grh-compact New/Exchange/AlgebraicPartDefs.lean:249 at commit 72fead1, modified as described in REFERENCE.md.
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
namespace Data.Pair
variable {p} {n : Type} [Fintype n] (H : p.HasLiftRank n) (ϑ)

/-- The lift Ξ_ϑ of the trivial character from the definite U(1) to the definite U(2z) for νϑ, at
scale (π̄·per)^{Σ_τ (c_τ − z)} (π = `Data.piG`, per = `Parameters.jetScale`), times κ₀^|n|,
κ₀ = `Parameters.vacuumScale`. -/
noncomputable def excerpt_trivialLift := (P.vacuumScale D.s ^ Fintype.card n *
  (star ↑D.piG * P.jetScale D.s) ^ ∑ τ, (p.c τ - p.z)) • (lValueData H ϑ).trivialLift

end Data.Pair

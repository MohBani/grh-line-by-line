-- Excerpt of grh-compact New/Lift/CupProductBound.lean:73 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.CupProductBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

noncomputable section
namespace Lift
open KummerChart Topology crysCocycles FrobGroup Submodule IsLocallyConstant Finset
variable {p} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ] {O}
variable {k} (S S' : PairingSide O)
variable {S S' e} (P : Pairing S.toGalLattice S'.toGalLattice) (n : FrobGroup Γ)

lemma Pairing.excerpt_smul_wittPairing x y : n • P.wittPairing x y = P.wittPairing (n • x) (n • y) :=
  .symm (baseChangePairing_map _ (P.modPairing_rho _) ..)

end Lift
end

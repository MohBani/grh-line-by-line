-- Excerpt of grh-compact New/Lift/CupProductBound.lean:69 at commit 72fead1, modified as described in REFERENCE.md.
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

lemma excerpt_wittFst_smul : ∀ x, S.wittFst (n • x) =
  n • S.wittFst x + S.trivLattice.wittMap S.kerLattice (.fst .. ∘ₗ extensionRep S.α (snd n) ∘ₗ
  .inr ..) (n • S.projTriv.wittMap x) := diagTensor_induction (by simp; simp [extensionRep])

end Lift
end

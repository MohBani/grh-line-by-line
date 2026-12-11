-- Excerpt of grh-compact New/Filling/LevelBridge.lean:80 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.LevelBridge

noncomputable section
namespace Filling
open NumberField Matrix Complex Circle Finset Real Prod intGL IsHermUnit
section
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} {R R' : Type}
  [CommRing R] [CommRing R'] (f : R →+* R')
attribute [local simp] BlockTriangular coe_ratToFin GT unipotentChar toLatBasis h termPosition
  val_toBesselH_apply_coe mul_assoc fourierChar_apply inclHFin funext_iff
attribute [local aesop simp] selfDualChar gIdele splitGram middleGram latMiddleGram
  besselLatticeBasis FI.level
variable {c s c' t c'' x} {γ δ : S.G E} (u)

theorem excerpt_norm_selfDualChar : ‖S.selfDualChar x‖ = 1 := by
  have h1 : ‖S.selfDualChar x‖ = 1 := norm_coe _
  exact h1

end
end Filling
end

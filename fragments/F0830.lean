-- Excerpt of grh-compact New/Filling/LevelBridge.lean:32 at commit 72fead1, modified as described in REFERENCE.md.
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

lemma excerpt_map_mem_unitriangularOn {r h} {H : Subgroup (GL 𝔰.BesselIndex _)} {γ} :
    γ ∈ (agreeWithOneOn r _ h).subgroupOf H → .map f γ.1 ∈ agreeWithOneOn r _ h := by aesop

end
end Filling
end

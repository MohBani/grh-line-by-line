-- Excerpt of grh-compact New/Filling/LevelBridge.lean:140 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.LevelBridge

noncomputable section
namespace Filling
open NumberField Matrix Complex Circle Finset Real Prod intGL IsHermUnit
variable {E} [Field E] [CMType E] {𝔰} (S : Filling E 𝔰) {F} [CommRing F]
attribute [local instance 0] starRingOfComm

lemma excerpt_gIdele_mem : ↑S.gIdele ∈ Ô E := by simp [gIdele, mul_mem]

end Filling
end

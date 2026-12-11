-- Excerpt of grh-compact New/Filling/AmplitudeSums.lean:25 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.AmplitudeSums

open NumberField MeasureTheory Measure Complex ENNReal Classical Finset Fintype
namespace Filling
variable {E} [Field E] [CMType E] {𝔰} {S :
  Filling E 𝔰}
attribute [local simp] mul_assoc SMul.smul
variable {A : Subgroup 𝔰.G₁} (ν : Measure A) [h : IsUnimodularHaar ν]

lemma excerpt_measurePreserving_pi_orbitMeasure {P} [Fintype P] :
  MeasurePreserving (fun p ↦ (p.2 · |>.1) * p.1) (.prod (.pi fun _
  ↦ orbitMeasure ν volume) (.pi fun _ ↦ ν)) (@volume (P → 𝔰.G₁) _) := (measurePreserving_pi _ _
  fun _ ↦ measurePreserving_orbitMeasure).comp (measurePreserving_arrowProdEquivProdArrow ..).symm

end Filling

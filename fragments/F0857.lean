-- Excerpt of grh-compact New/Filling/GlobalToLocal.lean:96 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.GlobalToLocal

open Complex Subgroup Classical ComplexOrder ENNReal Function Matrix MeasureTheory SemilocalField
  Set Valued
namespace Filling
variable {E} [Field E] [CMType E] {𝔰} (S : Filling E 𝔰) (T : Finset (FinPlace E))
variable {𝔰 : Shape} (S : Filling E 𝔰) (T : Finset (FinPlace E)) [T.StarStable] (x :
  S.GFin)
variable {S : Filling E 𝔰} {T : Finset (FinPlace E)} [T.StarStable] {x : S.GFin}

lemma excerpt_mem_latStabilizer_iff : x ∈ S.latStabilizer ↔ S.IsIntegralOff T x ∧ S.toPlaces T x ∈
  unitaryLevel O 1 _ := by simp [latStabilizer, ← unitaryLevel_one, mem_unitaryLevel_iff (T := T)]

end Filling

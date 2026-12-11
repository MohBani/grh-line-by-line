-- Excerpt of grh-compact New/Filling/AmplitudeSums.lean:192 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.AmplitudeSums

open NumberField MeasureTheory Measure Complex ENNReal Classical Finset Fintype
namespace Filling
variable {E} [Field E] [CMType E] {𝔰} {S :
  Filling E 𝔰}
attribute [local simp] mul_assoc SMul.smul
variable {A : Subgroup 𝔰.G₁} (ν : Measure A) [h : IsUnimodularHaar ν]
variable [σ : Side]
variable [StablyUnram E] [S.IsAdmissible] (T c s c')
variable {T} (hT : S.IsStable T)
include hT

lemma excerpt_amplitudeSum_eq_zero_of_not_agrees (hs : ¬S.Agrees s) : S.amplitudeSum T c s c' = 0 :=
  by_contra (hs fun _ _ _ _ _ ↦
  eq_of_inv_mul_eq_one <| smul_left_injective _ · (by simp [← amplitudeSum_besselU_mul, *]))

end Filling

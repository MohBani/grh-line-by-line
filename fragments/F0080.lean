-- Excerpt of grh-compact New/Rows/LiftVolumeHeight.lean:31 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.LiftVolumeHeight

open Module ComplexConjugate Finset Function PolyRep IsAlgClosed LinearMap Matrix NumberField
  AuxPair Real Space LevelPlaces.LevelForm
variable {T U V} [NormedAddCommGroup T] [InnerProductSpace ℂ T] [Module.Finite ℂ T]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [Module.Finite ℂ V] {gl : T →ₗ[ℂ] V} {u : U →ₗ[ℂ] V} {A} {γ : ℂ} (k : ℂ)
namespace Data

lemma excerpt_adj (h : u.adjoint ∘ₗ gl = γ • A) :
  gl.adjoint ∘ₗ u = conj γ • A.adjoint := by simpa [map_smulₛₗ] using congr(adjoint $h)

end Data

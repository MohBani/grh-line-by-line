-- Excerpt of grh-compact New/Selmer/LevelPlacesChosen.lean:20 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.LevelPlacesChosen

open Matrix.GeneralLinearGroup Polynomial Units AlgHeckeChar WeilData AutChar.HasWeight
variable {P} (D : Data P) (ℓ) [ThePrime ℓ]

theorem Data.excerpt_amc x : algebraMap D.E Ω x ∈ cycloField D.cycloConductor := by
  have h1 : algebraMap D.E Ω x ∈ cycloField D.cycloConductor := Subtype.prop _
  exact h1


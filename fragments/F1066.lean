-- Excerpt of grh-compact New/Seesaw/GradingsOfY.lean:107 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.GradingsOfY

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

noncomputable section
open Fin Kf MatMul Matrix NeZero
section
variable {P} {D : Data P} (ϑ : D.TameChar) (j) (s : D.G) (N T : Type) [Fintype N] [Fintype T] {E}
  [Field E] [CMType E] (X : LevelPlaces E)

/-- The chain of lifts ι_μ, on all forms of principal level g on Y₀. -/
def Data.excerpt_ι := (Space.toAlgForm _ D.isHCParam_Y).1 ∘ₗ liftChainY ϑ _

end
end

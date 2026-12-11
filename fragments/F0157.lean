-- Excerpt of grh-compact New/Seesaw/GradingsOfY.lean:86 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.GradingsOfY

noncomputable section
open Fin Kf MatMul Matrix NeZero
section
variable {P} {D : Data P} (ϑ : D.TameChar) (j) (s : D.G) (N T : Type) [Fintype N] [Fintype T] {E}
  [Field E] [CMType E] (X : LevelPlaces E)

set_option maxHeartbeats 1000000 in
lemma Data.excerpt_isArrow_datumY {j} (hj : j < D.m) : IsArrow (thetaKernelY ϑ j) (typeKernel (D.paramY j)
  _) (typeKernel (D.paramY _) _) (datumY ϑ j) ∧ IsArrow (thetaKernelY ϑ j).swap
  (star (typeKernel (D.paramY _) _)) (star (typeKernel (D.paramY j) _)) (datumY ϑ j) :=
  (D.paramsCorrespond_grid false _ _ _ _ rfl).isEdge_jointHarmonic.isArrow _ _ (upsilonY ..).2

end
end

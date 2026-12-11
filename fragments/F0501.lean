-- Excerpt of grh-compact New/Selmer/FitTwists.lean:145 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.FitTwists

seal Finset.univ Finset.sum Finset.prod
open Module Complex Fint LinearMap Matrix MonoidHom Submodule LevelPlaces.LevelForm ComplexOrder Gf
  Representation
variable {E r n} [Field E] [CMType E] [WeilData E] [Fintype r] [Fintype n] {ℓ : ℕ} [Fact ℓ.Prime]
  (ι : ℂ ≃+* PadicAlgCl ℓ) (O : AuxPair E r n) {w} (hw : _ ≠ w) (hS :
  w ∉ O.places.conjClosure) (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV) {e₀' :
  MonoidAlgebra ℂ (O.ChosenGL r)} {Z' : Submodule ℂ O.FormV}
variable {P} (D : Data P) {s} (V : Space D.E D.RowIndex s) {p y} {w : _}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- If y has Hecke eigensystem p on V, w ≠ w̄ and neither w nor w̄ is a chosen place, then y is
spherical at w and the Hecke polynomial at X acts on it by ∑_i (−X)^i q^{i(i−1)/2} p(w,i), q
the norm of w. -/
theorem Data.excerpt_isSphericalWith_of_mem_eigenPart (hy : y ∈ D.eigenPart V p) (h : D.IsSplitOffLevel w) :
  IsSphericalWith (V.formRep _) h.1 (heckePolyEval D.RowIndex w (p ⟨w, ·⟩)) y.1 :=
  isSphericalWith_of_heckeSplit (levelSpace_anti (maxCompactAt_le_levelOf h.2) y.2)
  (by simpa [heckeOperator, h, Subtype.ext_iff] using (mem_iInf _).1 hy ⟨w, ·⟩)


-- Excerpt of grh-compact New/Selmer/AptTuples.lean:73 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.AptTuples

open Data Finset Fint Gf LinearMap Matrix NeZero
variable {P} (D : Data P) (ℓ : ℕ) [ThePrime ℓ]
variable {D ℓ} {n} [Fintype n] {O : CoeffRing ℓ} {R} {u : AbsGal D →* Matrix n n O} (h :
  IsLatticeIn R u)
variable {r} {n : Type} [Fintype r] [Fintype n] {O : AuxPair D.E r n} {c : (i : O.ChosenIndex) →
  Polynomial (ResField (O.chosenPlace i))} {ϑ y w} (hw : _ ≠ w) (hS : w ∉ O.places.conjClosure)
namespace IsApt

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_range_tupleProj_mem_invtSubmodule X : (tupleProj O c).range ∈ (O.heckePolyOnForms hw hS
  X).invtSubmodule := O.range_groupAlgAction_mem_invtSubmodule fun _ _ ↦ (map_smul ..).trans
  (congrArg _ (map_heckePolyOp (algFormRep _ _ _) X fun _ h ↦ by rw [← Module.End.mul_apply,
  ← (commute_supportedOn_trivialOn h (by grind [liftResidue, mem_trivialOn, mem_supportedOn])).map,
  Module.End.mul_apply]).symm)

end IsApt

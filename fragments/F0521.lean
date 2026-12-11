-- Excerpt of grh-compact New/Selmer/HeckeStableSubspaces.lean:112 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.HeckeStableSubspaces

open Finset Fint Fintype Matrix NumberField Polynomial Submodule LevelPlaces.LevelForm
variable {P} (D' : Data P) (ϑ' : D'.Twist) {D : Data P} (ϑ : D.Twist) {p : D.Pair} {j} (H :
  p.IsRankOne j) {r n} [Fintype r] [Fintype n] {O : AuxPair D.E r n} {Z : Submodule ℂ O.FormV}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_orthogonal_mem_invtSubmodule_hecke (hT : ∀ w hw hS X,
  Z ∈ (O.heckePolyOnForms (w := w) hw hS X).invtSubmodule) w hw hS X :
  Zᗮ ∈ (O.heckePolyOnForms (w := w) hw hS X).invtSubmodule := fun y m _ a ↦ inner_eq_zero_symm.1
  ((innerAt_heckePolyOnForms ..).trans (inner_eq_zero_symm.1 (m _ (hT _ _ (by aesop) _ a))))


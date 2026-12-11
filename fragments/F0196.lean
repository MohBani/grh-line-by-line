-- Excerpt of grh-compact New/Heights/OneDeterminant.lean:115 at commit 72fead1, modified as described in REFERENCE.md.
import New.Heights.OneDeterminant

open Module InnerProductSpace Finset EuclideanSpace Complex Matrix WithLp Fintype AddChar Submodule
  OrthonormalBasis LinearMap
variable {G H k n m} [Group G] [Fintype G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Field k]
  [Fintype n] [Fintype m] (b : OrthonormalBasis m ℂ H) {u v : G → H}
open Real NormedField
variable {Θ V W S : Type} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [Module.Finite ℂ V] [Module.Finite ℂ W]

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- In a finite-dimensional complex vector space V, a linearly independent family y of n vectors
extends to a basis by adding finitely many members of a spanning set S. -/
theorem excerpt_exists_extend_basis_of_span_eq_top {n S} {y : Fin n → V} (i : LinearIndependent ℂ y) (h :
  span ℂ S = ⊤) :
  ∃ k z, (∀ a : Fin k, z a ∈ S) ∧ LinearIndependent ℂ (y ⊕ᵥ z) ∧ finrank ℂ V = n + k := by
  choose w a _ j using exists_fun_fin_finrank_span_eq ℂ ((span ℂ (.range y)).mkQ '' S)
  choose z hz e using a
  exists _, z, hz, (linearIndependent_span i).sumElim_of_quotient z (funext e ▸ j :)
  rw [span_image, h, ← range_eq_map, range_mkQ, ← finrank_quotient_add_finrank,
    finrank_span_eq_card i]; simp; lia


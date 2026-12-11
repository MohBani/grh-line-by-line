-- Excerpt of grh-compact New/Curve/TightFrameExists.lean:12 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.TightFrameExists

open ComplexConjugate Finset Ideal NeZero Polynomial ZMod
variable {P : Parameters} {s} {p : ℕ} [Fact p.Prime] [ι : PadicPlace p]

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
lemma Parameters.excerpt_coe_trace_eq_sum z : Algebra.trace P.K (P.E s) z = ∑ τ, Φ τ z := P.phi_algebraMap
  s 1 _ ▸ by simp [← phi_mul, trace_eq_sum_automorphisms, reindex_equiv (P.galOfPlace s)]

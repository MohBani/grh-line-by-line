-- Excerpt of grh-compact New/Columns/ChainValuation.lean:236 at commit 72fead1, modified as described in REFERENCE.md.
import New.Columns.ChainValuation

open Module Finset Fintype Matrix MvPolynomial NumberField Representation Space Submodule Valued
variable {E : Type} (n : Type) [Field E] [CMType E] [WeilData E] [Fintype n] (α : AutChar E) (c :
  NumberField.InfinitePlace E → ℕ) (𝔪 : Modulus E) (ψ : (w : FinPlace E) → MulChar (ResField w) ℂ)
variable {n α c 𝔪 ψ}
variable {E n : Type} [Field E] [CMType E] [Fintype n] {κ} {e :
  InfinitePlace E → ℤ} {P} (D : Data P) {j : ℕ} (w :
  D.piPlaces) {K} [IsLevel (E := E) (n := n) K] (ϑ)
namespace Data

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let T = ∏_{w∈s}(1 − z_w) (`Data.ramifyingOp`), s a set of primes dividing π. For a subspace p of
columns, dim T⁻¹p ≤ dim p + |s|·dim(columns)/(N − 1), and T makes B-short columns 4^{|s|}B-short. -/
theorem excerpt_ramifyingOp_finrank_comap_and_short s p : finrank ℂ (Submodule.comap (D.ramifyingOp s) p) ≤
  finrank ℂ p + #s * (D.N - 1 : ℝ)⁻¹ *
  finrank ℂ D.Column ∧ ∀ B φ, IsShort B φ.1 → IsShort (4 ^ #s * B) (D.ramifyingOp s φ).1 := by
  induction' s using cons_induction with w s _ a generalizing p
  rw [(by simp [ramifyingOp] : D.ramifyingOp ∅ = 1)]; simp; rfl
  erw [card_cons, ramifyingOp, prod_cons, map_mul, map_sub, map_one, asAlgebraHom_of,
    p.comap_comp (D.ramifyingOp s)]
  use by grw [(a _).1, (by simpa [↓← finrank_eq_rank, ← Nat.cast_add] using
    (1 - D.centralRep (D.centralGen w)).lift_rank_comap_le :), Nat.cast_add,
    finrank_ker_one_sub_centralGen_le]; grind, by simpa [pow_succ', mul_assoc] using!
    ((a p).2 · · · |>.sub_translate (scalarFin_centralGen_mem ..).1)

end Data

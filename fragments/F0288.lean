-- Excerpt of grh-compact New/Lift/LongGap.lean:244 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.LongGap

open Algebra Finset IsDiscreteValuationRing LinearMap Module Polynomial Submodule Lift.Pairing
  Lift.KummerChart.JumpLattice
namespace Lift.KummerChart.PairingSide
variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {S S' :
  PairingSide O} {c : S.C} {i : Letter} (S : PairingSide O) (i : Letter) (S' : PairingSide O) (c' :
  S.C) (i' : Letter) (e : ℕ) (o₁ o' : ℕ → ℤ → ℤ)
variable {S S' : PairingSide O} {c : S.C} {i : Letter} {c' :
  S'.C} {l κ s e e' : ℕ} {o} {o' o₁ : ℕ → ℤ → ℤ} {o₂ o₃ x w y} {P : S.SidePairing S'} {n} (hK :
  n ∈ P.thirdSide.pointsOver 1 (i.stepBack l) κ o₂ o₃ ∧ ∀ a, Antitone (o₂ a)) (hx :
  x ∈ S.pointsOver c i e o₁ o) (hw : w ∈ S.kerWithExponents i o) (hy :
  y ∈ S'.kerWithExponents i o') (H : ∀ a, ∀ u ∈ S.U (i.stepBack a), ∀ u' ∈ S'.U (i.stepBack a), 0 <
  frobExponent l 0 o₂ a (-u - u' - 1) + o a u + o' a u') (g : galMonoid) (I : Finset ((_ : ℕ) × ℤ))

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
include hK hw hy H in
/-- For paired sides let w, y lie over 0 with exponents o, o' at i, and let the third side have
at σ^{−l}i a point over p^κ with antitone exponents o₂. If o(a,u) + o'(a,u') + [a ≥
l]·o₂(a−l, −u−u'−1) > 0 for all jumps, then (zτw, y), (w, zτy) are safe for κ
(`Lift.Pairing.IsSafe`; zτ is the unit `zTauUnit`). -/
theorem SidePairing.excerpt_isSafe_of_exponents : IsSafe P κ (zTauUnit • w) y ∧
  IsSafe P κ w (zTauUnit • y) := by
  obtain ⟨⟨w, a, ⟨⟨⟩⟩⟩, ⟨⟨-, N, M⟩, A⟩, y, b, ⟨⟨⟩⟩⟩ := exists_inclKer_eq_of_projTriv_eq_zero hw,
    hK.imp phi_pow_smul_mem_pointsOver (· <| · - l), exists_inclKer_eq_of_projTriv_eq_zero hy
  refine (by simpa [smul_comm _ k.zTauUnit, mem_letterPart_iff_letterProj.1 a.1.2,
    wittPairing_constantAt_and_thirdPairing i, N, IsSafe, smul_smul, -nsmul_eq_mul]
    using! ·) (mem_span.1 ((tateLattice O).tau_pow_smul_mem_ainfLattice_of_chi 1 ((S.tensorLattice
    S').wittPairing_mem_withExponents P.thirdPairing_equivariant M.1 (wittPairing_mem_withExponents
    (b := TensorProduct.mk ..) (c'' := fun a v ↦ 1 - frobExponent l 0 o₂ a (-v - 1)) (by simp) a
    b ?_) ?_)) (comap (k.z.1 • (DiagTensor.map (mkQ _ ∘ₗ P.toZp)).restrictScalars _)
    (smallPart P.m)) fun _ ⟨t, e⟩ ↦ e ▸ ⟨_, smul_of_tower_mem _ (P.toZp t)
    (teichmuller_mem_wittMaxIdeal (k.chart.4 <| k.seriesMap_X ▸ ·.map _)), by
    simp [k.z_eq_teichmuller, mul_smul, ← map_smul, smul_def', smul_comm]⟩)
  all_goals
    clear * - A H; intro a u _ t _ v
    obtain _ := @A a (-v - 1), @A a u; grind

end Lift.KummerChart.PairingSide

-- Excerpt of grh-compact New/Lift/LongGap.lean:331 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.LongGap

open Algebra Finset IsDiscreteValuationRing LinearMap Module Polynomial Submodule Lift.Pairing
  Lift.KummerChart.JumpLattice
namespace Lift.KummerChart.PairingSide
attribute [-simp] Equiv.Perm.coe_inv map_mul map_one smul_right_inj
variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {S S' :
  PairingSide O} {c : S.C} {i : Letter} (S : PairingSide O) (i : Letter) (S' : PairingSide O) (c' :
  S.C) (i' : Letter) (e : ℕ) (o₁ o' : ℕ → ℤ → ℤ)
variable {S S' : PairingSide O} {c : S.C} {i : Letter} {c' :
  S'.C} {l κ s e e' : ℕ} {o} {o' o₁ : ℕ → ℤ → ℤ} {o₂ o₃ x w y} {P : S.SidePairing S'} {n} (hK :
  n ∈ P.thirdSide.pointsOver 1 (i.stepBack l) κ o₂ o₃ ∧ ∀ a, Antitone (o₂ a)) (hx :
  x ∈ S.pointsOver c i e o₁ o) (hw : w ∈ S.kerWithExponents i o) (hy :
  y ∈ S'.kerWithExponents i o') (H : ∀ a, ∀ u ∈ S.U (i.stepBack a), ∀ u' ∈ S'.U (i.stepBack a), 0 <
  frobExponent l 0 o₂ a (-u - u' - 1) + o a u + o' a u') (g : galMonoid) (I : Finset ((_ : ℕ) × ℤ))
variable (h : S.SidePairing S') {a κ η H W : ℕ} {b : Letter → ℕ} {ε : Letter → ℤˣ} {i : Letter} {c :
  S.C}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Paired sides, jump sets in opposite windows, p^κE^a kills for the three extensions, no non-zero
multiple of p within 6(a+η+W) of 0, ±b_i. Let the sets miss [−a, 0), or: unramified, p ≥ 5, η ≥ 1,
second sets in [−η, 0]. Then `Lift.Pairing.ScaledCupBounds` holds with any exponent
H ≥ 3(κ + (48(a+η+W)+4)d), d = `differentExp`.

Rank-free exponents for crystalline classes at large weights. -/
lemma SidePairing.excerpt_scaledCupBounds_of_killsCokernel (hK : ∀ i, h.thirdSide.KillsCokernel i κ a ∧
  S.KillsCokernel i κ a ∧ S'.KillsCokernel i κ a) (hs : ∀ i, NoMultipleNear p (6 * (a + η + W)) (b
  i)) (hU : ∀ i, IsInJumpWindow η (-ε i) (b i) W (S.U i) ∧ IsInJumpWindow η (ε i) (b i) W (S'.U i))
  (h₀ : (∀ i u, u ∈ S.U i ∨ u ∈ S'.U i → u ∉ Ico (-↑a) 0) ∨ IsUnramified ∧ 5 ≤ p ∧ 1 ≤ η ∧ ∀ i,
  S'.U i ⊆ .Icc (-η) 0) (hH : 3 * (κ + (8 * (6 * (a + η + W)) + 4) * differentExp) ≤ H) c c' :
  h.ScaledCupBounds H c c' := by
  let D := raisedAtE (2 * a + η)
  obtain t | ⟨hk, hp, t⟩ := h₀
  have y i := pointsOver_nonempty_of_noMultipleNear
    (pointsOver_nonempty_of_killsCokernel (hK i).2.2 c') (hs i) D ?_
  let l := 0; rotate_right; let l := 1
  have y i := pointsOver_nonempty_of_noMultipleNear (i := i) ⟨_, phi_pow_smul_mem_pointsOver
    (l := 1) (pointsOver_nonempty_of_noMultipleNear (pointsOver_nonempty_of_killsCokernel
    (killsCokernel_of_isUnramified 0 0 ?_ hk hp) c') (hs i) D ?_).some_mem⟩ (hs i) (D ·.pred) ?_
  any_goals refine h.scaledCupBounds_of_points_at_cuts ⊤ (ε · = 1 ∧ l = 0) 1 (by
    simp; tauto) fun i _ ↦ ⟨⟨_, 0, pointsOver_nonempty_of_noMultipleNear
    (pointsOver_nonempty_of_killsCokernel (hK i).2.1 c) (hs i) D ?_, ⟨⟩, ?_⟩,
    ⟨_, ite (ε i = 1) l 0, y i, ⟨⟩, ?_⟩, pointsOver_nonempty_of_killsCokernel (hK i).1 1, ?_⟩
  all_goals clear * - t hU; rintro ⟨⟩ <;> simp +zetaDelta [Antitone, ← Units.val_eq_one,
    raisedAtE] <;> intros <;> and_intros <;> grind

end Lift.KummerChart.PairingSide

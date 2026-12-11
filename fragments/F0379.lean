-- Excerpt of grh-compact New/Lift/LongGap.lean:153 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- If p^κ E^s kills the cokernel at the letter i (`Lift.KummerChart.PairingSide.KillsCokernel`),
then for each c in C there is a point over p^κ c whose exponents and depth are −u − s at E and −u at
φ^a E, a ≥ 1. -/
theorem excerpt_pointsOver_nonempty_of_killsCokernel (hK : S.KillsCokernel i κ s) c : (S.pointsOver c i κ
  (raisedAtE (-s)) (raisedAtE (-s))).Nonempty := have ⟨x, ⟨m, t⟩, e⟩ :=
    (exists_lift_of_mem_liftIdeal hK).choose_spec _ (constantAt_mem_locLetterPart c)
  ⟨_, frobEUnit_zpow_smul_mem_kisinLoc.2
    m, by simp [e, inv_smul_eq_iff, frobEUnit_pow_smul, frobE_eq]; module,
    frobEUnit_zpow_mem_withExponents 0 (-s) t,
    smul_sub_mem_withExponents (frobEUnit_zpow_mem_withExponents _ _ t)⟩

end Lift.KummerChart.PairingSide

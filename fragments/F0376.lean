-- Excerpt of grh-compact New/Lift/LongGap.lean:218 at commit 72fead1, modified as described in REFERENCE.md.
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
theorem excerpt_phi_pow_smul_mem_pointsOver (hw : w ∈ S.pointsOver c (i.stepBack l) e o o') :
  FrobGroup.φ ^ l • w ∈ S.pointsOver c i e (frobExponent l 0 o) (frobExponent l 1 o') :=
  ⟨phi_pow_mem_kisinLoc hw.1, by simp [hw.2.1, smul_comm, phi_pow_smul_constantAt,
  Equiv.Perm.coe_inv], phi_pow_mem_withExponents hw.2.2.1,
  fun g ↦ have Y := phi_pow_mem_withExponents (smul_sub_mem_kerWithExponents hw g).1
  Eq.subst (by simp [← frobGroup_smul_smul, ← zTauUnit_smul, smul_sub, smul_phi_pow_comm])
    (mem_withExponents_of_mem_hodgeFil (smul_mem _ (FrobGroup.φ ^ l • k.zTau) Y)
    fun a u v c μ e ↦ have c : a < l := by lia
    by simpa [c, zTau] using mul_mem_hodgeFil (phiInvToBdR_mem_hodgeFil_one_iff.2
      ((frobE_dvd_phi_pow_tau c).mul_right _)) (Y.2 a u v μ e))⟩

end Lift.KummerChart.PairingSide

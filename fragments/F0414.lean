-- Excerpt of grh-compact New/Lift/LongGap.lean:229 at commit 72fead1, modified as described in REFERENCE.md.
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
theorem excerpt_wittPairing_constantAt_and_thirdPairing
  i : letI B := JumpLattice.wittPairing (C := S.kerLattice) (.lsmul O _); (∀ w,
    B (P.thirdSide.constantAt i 1) w = S.letterProj i w) ∧ ∀ n w y, DiagTensor.map (mkQ _ ∘ₗ P.toZp)
    (JumpLattice.wittPairing (C := tateLattice O) P.thirdPairing n (JumpLattice.wittPairing (C :=
    S.tensorLattice S') (TensorProduct.mk ..) w y)) = P.wittPairing (B ((projTriv _).wittMap n) w)
    y := ⟨diagTensor_induction (by simp [constantAt, wittPairing_letterProj_left]),
  diagTensor_induction fun _ _ ↦ diagTensor_induction fun _ _ ↦ diagTensor_induction
  (by simp [thirdPairing, modPairing,
  mul_assoc, -nsmul_eq_mul]; simp [← map_nsmul, ↓nsmul_quot_eq_zero])⟩

end Lift.KummerChart.PairingSide

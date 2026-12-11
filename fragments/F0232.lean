-- Excerpt of grh-compact New/Lift/LongGap.lean:105 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- An invariant functional μ on Y with μ(1 ⊗ Y) in a B_dR^+-submodule W of B_dR extends to an
invariant functional on the extension of C by Y that maps the A_inf-span of the lattice into
W. -/
theorem excerpt_exists_extend_form (W : Submodule BdRPlus _) {μ} (h : μ ∈ S.forms) (m : ∀ t,
  μ (.mk 1 t) ∈ W) : ∃ ν ∈ S.extLattice.forms, S.extLattice.ainfLattice ≤
  (W.restrictScalars _).comap ν ∧ ν ∘ₗ S.inclKer.wittMap = μ := by
  let Λ := (μ.restrictScalars _ ∘ₗ DiagTensor.mk 1).liftBaseChange Bcris
  have H (g : k.Γ') y : Λ (tensorAction _ (toGp g.1) (S.ρ g) y) = toGp g.1 • Λ y := by
    induction y <;> simp_all [Λ, tensorAction, h _, smul_def']
  choose v F using (S.α · |>.2)
  have f c (g : k.Γ') := by simpa [↓H, Λ] using congr(Λ $(F c g))
  choose a b d using fun c ↦ by simpa using BdR.exists_sub_mem_of_smul_sub_mem k.Γ' W (f c · ▸ m _)
  let e := finBasis ℤ_[p] S.C
  let ⟨ν, q⟩ :=
    S.trivLattice.exists_functional_extend (e.constr ℕ ((Λ ∘ v - algebraMap _ _ ∘ a) ∘ e))
  use μ ∘ₗ ↑S.wittFst + ν ∘ₗ S.projTriv.wittMap, fun (t, c) g ↦ ?_, span_le.2 ?_, LinearMap.ext
    (diagTensor_induction ?_) <;> simp [Λ, sum_mem, smul_of_tower_mem, add_mem_cancel_left, *]
  rw [← e.sum_repr c]
  simp [*, extensionRep, -Basis.sum_repr, smul_sum, smul_sub, smul_comm, h t, add_assoc]

end Lift.KummerChart.PairingSide

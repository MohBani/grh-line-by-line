-- Excerpt of grh-compact New/Lift/HodgeExpansion.lean:134 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.HodgeExpansion

noncomputable section
namespace Lift.KummerChart.JumpLattice
open Submodule DistribSMul algebraMap Module Matrix Set FrobGroup
variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {L :
  JumpLattice O} {a : ℕ} {i : Letter} {n : ℤ} {x : L.Ambient} (Q : Submodule Ainf L.Ambient)
variable {p : _} [ThePrime p] [Γ : GroupOverGp p] {k : Lift.KummerChart Γ} {O : _} {L A C :
  Lift.KummerChart.JumpLattice O} (b
  : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier) {x : L.Ambient} {y : A.Ambient}
variable {b} {i : Letter} {n : ℤ} {μ : L.Functional} {l : ℕ} {c : ℕ → ℤ → ℤ}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
lemma excerpt_phi_pow_mem_withExponents (hx : x ∈ withExponents (i.stepBack l) c) :
  φ ^ l • x ∈ withExponents i (frobExponent l 0 c) :=
  ⟨hx.1.imp (span_kisinLoc ▸ (mapsTo_span (f := semilinearAct _) (fun _ ↦ phi_pow_mem_kisinLoc) ·))
  phi_pow_smul_mem_letterPart_iff.2, fun a u v μ e ↦ by
  obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := (lt_or_ge a l).imp (·.dest) (·.dest) <;>
    simp [valueAt, Nat.succ_add, pow_add, mul_smul] at *
  exacts [saturateBy_induction hx.1.1 (by simp_all [kisinAinf, formsOfType, pow_succ, mul_smul])
    fun b y ↦ (mul_mem_hodgeFil_iff_of_not_frobE_dvd (not_frobE_dvd_frobE_of_ne
    (m + b).succ_pos.ne) 1).1 ∘ by simp [↓← valueAt_zero, frobE_eq, frobGroup_smul_smul, smul_smul,
    ← pow_succ', pow_add, mul_assoc], hx.2 m u v μ e]⟩

end Lift.KummerChart.JumpLattice
end

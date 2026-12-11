-- Excerpt of grh-compact New/Lift/HodgeExpansion.lean:90 at commit 72fead1, modified as described in REFERENCE.md.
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
theorem excerpt_wittPairing_mem_saturateBy {T s t} {Q : Submodule Ainf _} : y ∈ saturateBy T s →
  x ∈ saturateBy T t → (∀ {y x}, y ∈ s → x ∈ t → wittPairing b y x ∈ Q) → wittPairing b y x ∈
  saturateBy T Q := fun ⟨_, r, a⟩ ⟨_, s, b⟩ ↦ (⟨_, mul_mem r s, by simpa [mul_smul] using · a b⟩)

end Lift.KummerChart.JumpLattice
end

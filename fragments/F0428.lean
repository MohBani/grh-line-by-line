-- Excerpt of grh-compact New/Lift/HodgeExpansion.lean:120 at commit 72fead1, modified as described in REFERENCE.md.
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
theorem excerpt_valueAt_coordRetract_sub_mem_hodgeFil (hμ : μ ∈ forms) (y : L.kisinLocAinf) {v} (hv :
  v ∈ valueField l) : valueAt l μ y - v ∈ hodgeFil n → valueAt l μ (coordRetract y) - v ∈ hodgeFil
  n := have ⟨_, r, w, e⟩ := mem_span_set'.1 (span_kisinLoc.ge y.2)
  by simpa [coordRetract_sum _ e, ← e, S_smul, sub_eq_neg_add] using
                      sum_map_mem_of_valueField k.coord₀ (Option.rec _ _) (·.elim 1 r) (·.rec
    (neg_mem hv) (valueAt_mem_valueField hμ <| w · |>.2))

end Lift.KummerChart.JumpLattice
end

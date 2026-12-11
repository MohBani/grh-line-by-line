-- Excerpt of grh-compact New/Lift/CokernelKillers.lean:120 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.CokernelKillers

open Finset Int Ideal Submodule Lift.KummerChart.JumpLattice
variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : Lift.KummerChart Γ} {O} {S :
  Lift.KummerChart.PairingSide O} {r l : ℕ} {i : Lift.KummerChart.Letter} {a c n κ : ℕ} {f :
  k.S} {s : Ainf} {L : Lift.KummerChart.JumpLattice O}
namespace Lift.KummerChart.PairingSide
attribute [local simp] Chart.frobE p_pow_mem_liftIdeal_self stdExponent zTau mul_dvd_mul mul_pow
  pow_dvd_pow pow_mul

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- If f in S lies in the ideal `Lift.KummerChart.PairingSide.liftIdeal` (modulus r, level l, letter
i), there is t in S such that (f − rt)y lifts to φ^{l*}N of the extension at i for every y in
φ^{l*}N(C) at i. -/
lemma excerpt_exists_lift_of_mem_liftIdeal (H : ↑f ∈ S.liftIdeal r l i) : ∃ t, ∀ y ∈
  S.trivLattice.locLetterPart l i, ∃ x ∈ S.extLattice.locLetterPart l i, S.projTriv.wittMap x =
  (f - r • t).1 • y := (mem_span_singleton_sup.1 H).imp' k.coord₀ fun t ⟨s, H, e⟩ y ⟨m, hy⟩ ↦
  (H ⟨y, ⟨_, tau_pow_smul_mem_ainfLattice_of_chi 0 (mem_withExponents_of_le
  hy), by simp [mem_letterPart_iff_letterProj.1 hy.1.2]⟩, rfl⟩).rec fun x ⟨hx, q⟩ ↦ ⟨_,
  ⟨Submodule.coe_mem _, coordRetract_mem_withExponents ⟨_, hx.1.1⟩ hx⟩, by
  simp [↓S.projTriv.map_coordRetract ⟨x, _⟩ ⟨_, smul_mem _ s m.1⟩ q, coordRetract, eq_sub_of_add_eq'
    e, k.coord₀_coe, exists_coordRetract.choose_spec _ _ m, ↓← map_nsmul, mul_comm]; rfl⟩

end Lift.KummerChart.PairingSide

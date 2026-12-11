-- Excerpt of grh-compact New/Lift/CokernelKillers.lean:46 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.CokernelKillers

open Finset Int Ideal Submodule Lift.KummerChart.JumpLattice
variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : Lift.KummerChart Γ} {O} {S :
  Lift.KummerChart.PairingSide O} {r l : ℕ} {i : Lift.KummerChart.Letter} {a c n κ : ℕ} {f :
  k.S} {s : Ainf} {L : Lift.KummerChart.JumpLattice O}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem Lift.KummerChart.JumpLattice.excerpt_tau_pow_smul_mem_ainfLattice_of_chi (c : ℕ) {x i} (hx :
  x ∈ L.withExponents i (stdExponent 0)) (hc : ∀ g x, L.ρ g x =
  χ g ^ (c : ℤ) • x := by simp) : tau ^ c • x ∈ L.ainfLattice := pow_mem_of_pow_mem
  (L.ainfLattice.comap (.toSpanSingleton ..)) (frame_theorem.2.1 _
  (frobKisinAinf_zero.le (mem_withExponents_stdExponent_iff.1 hx).1)) (Nat.sInf_le (by
  simp [hasJumps_of_cyclotomicGp_zpow c _ _, *, Units.smul_def, Multiset.mem_replicate]))


-- Excerpt of grh-compact New/Lift/CokernelKillers.lean:101 at commit 72fead1, modified as described in REFERENCE.md.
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
theorem excerpt_constantAt_mem_locLetterPart c : S.constantAt i c ∈ S.trivLattice.locLetterPart l i :=
  letterProj_mem_of_valueFieldPoints (by
  simpa [valueFieldPoints, frobKisinAinf, kisinAinf, le_saturateBy (mk_one_mem_ainfLattice _),
    forall_and] using fun _ m ↦ mem_valueField_of_fixed (m c))

end Lift.KummerChart.PairingSide

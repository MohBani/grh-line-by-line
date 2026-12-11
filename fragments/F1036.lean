-- Excerpt of grh-compact New/Lift/CokernelKillers.lean:78 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.CokernelKillers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

open Finset Int Ideal Submodule Lift.KummerChart.JumpLattice
variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : Lift.KummerChart Γ} {O} {S :
  Lift.KummerChart.PairingSide O} {r l : ℕ} {i : Lift.KummerChart.Letter} {a c n κ : ℕ} {f :
  k.S} {s : Ainf} {L : Lift.KummerChart.JumpLattice O}
namespace Lift.KummerChart.PairingSide

lemma excerpt_p_pow_mem_liftIdeal_self : p.cast ^ κ ∈ S.liftIdeal (p ^ κ) l i :=
  Ideal.mem_sup_left (by simp)

end Lift.KummerChart.PairingSide

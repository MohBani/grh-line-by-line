-- Excerpt of grh-compact New/Seesaw/IndexTypes.lean:173 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.IndexTypes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

noncomputable section
open Ideal Nat AutChar Finset Fint MulChar NeZero NumberField Parameters Polynomial
variable {P} (D : Data P) {w : FinPlace D.E} (a n j : ℕ) {S T α : Type}
namespace Data

/-- There is an integer π of E with ππ̄ = N, the level. -/
lemma excerpt_exists_pi_mul_star : ∃ π : 𝓞 D.E, π * star π = D.N :=
  (Prime.sq_add_sq ((D.N_modEq_one.of_dvd (by grind [Parameters])).trans_ne nofun)).rec fun a ⟨b,
  h⟩ ↦ StablyUnram.exists_i_c₀.imp' (a + b * ·) (h ▸ by simp; grind)

end Data
end

-- Excerpt of grh-compact New/Seesaw/IndexTypes.lean:161 at commit 72fead1, modified as described in REFERENCE.md.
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

/-- The level N satisfies m log b ≤ log N ≤ 30 m log b. -/
lemma excerpt_log_N_mem_Icc : .log D.N ∈ Set.Icc (D.m * D.logB) (30 * D.m * D.logB) := by
  grind [N, D.logLevelTarget_mem_Icc, (D.le_of_hasLogBound : √D.logB ≤ D.m * D.logB)]

end Data
end

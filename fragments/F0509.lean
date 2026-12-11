-- Excerpt of grh-compact New/Trace/GoodIdempotent.lean:27 at commit 72fead1, modified as described in REFERENCE.md.
import New.Trace.GoodIdempotent

noncomputable section
variable {P} (D : Data P) (ϑ : D.TameChar) (j : ℕ) {s} (V : Space D.E D.RowIndex s)
namespace Data

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- The number of lifts satisfies m = 2ϱ + 2, where ϱ = `Data.ϱ` is ⌊m/2⌋ − 1 truncated at
zero; so m is even and at least 2. -/
@[grind! .] theorem excerpt_m_eq_two_mul_varrho_add_two : D.m = 2 * D.ϱ + 2 := by grind [ϱ]

end Data
end

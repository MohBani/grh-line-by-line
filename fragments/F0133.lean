-- Excerpt of grh-compact New/Trace/GoodIdempotent.lean:48 at commit 72fead1, modified as described in REFERENCE.md.
import New.Trace.GoodIdempotent

noncomputable section
variable {P} (D : Data P) (ϑ : D.TameChar) (j : ℕ) {s} (V : Space D.E D.RowIndex s)
namespace Data
open Ideal

lemma excerpt_nonempty_modulus_places {D ϑ c b} [NeZero c] : Nonempty (@𝔪 P D ϑ c b).places :=
    ⟨_, mul_le_left.trans
  ((pow_le_self NeZero.out).trans (prod_places_le_iff.2 ⟨⟨0, chosenEquiv _ 1⟩, rfl⟩))⟩

end Data
end

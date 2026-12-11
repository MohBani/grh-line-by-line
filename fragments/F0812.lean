-- Excerpt of grh-compact New/Filling/NearTerms.lean:189 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.NearTerms

namespace Filling
open Subgroup Real NumberField Matrix Finset ComplexOrder Complex Fin Classical Nat
variable {R : Type} [CommRing R] [StarRing R] {𝔰 : Shape} {T : 𝔰.Form R} {s s' : T.G} {E : Type}
  [Field E] [CMType E] {S : Filling E 𝔰} {γ u : S.G E} {c : S.Classes} {c' : S.Classes} {r : S.GRes}
  {x : Fin (𝔰.ϱ + 1) → E} {y} (v)

lemma excerpt_frameImage_mul_of_mem_besselU0 : u ∈ besselU0 → frameImage (γ * u).1.1 =
  frameImage γ := by simp_all [mem_besselU0_iff, submatrix_mul_besselFrame]

end Filling

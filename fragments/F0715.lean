-- Excerpt of grh-compact New/RealPlace/Size.lean:99 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.Size

open Matrix FI Sum Fintype MatMul Finset Fin
variable {A l n : Type} [CommRing A] [StarRing A] {𝔰 : Shape} (T : 𝔰.Form A) {α β}
variable {T} {c d i j} {s g x u : T.G} {v w : 𝔰.BesselIndex → A} {a :
  Fin 𝔰.ϱ} {p q} {r : Aˣ} {S : Size T} {X Z : Matrix l 𝔰.BesselIndex A}
namespace Size
attribute [local simp] mul_sub zero_one_mem_ofSize neg_star_mem_ofSize level ite_mem ne_of_gt weylOn
  weylElem HasMatSize val_lt_of_le

lemma HasMatSize.excerpt_inv [IsHermUnit T.splitGram]
    (h : S.HasMatSize i x.1.1) : S.HasMatSize (i + 4) x⁻¹.1.1 :=
  (adjoint_apply_mem_ofSize (U.form_mul_inv_eq _) · · (by tauto))

end Size

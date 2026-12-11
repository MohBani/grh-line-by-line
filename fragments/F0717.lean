-- Excerpt of grh-compact New/RealPlace/Size.lean:61 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.Size

open Matrix FI Sum Fintype MatMul Finset Fin
variable {A l n : Type} [CommRing A] [StarRing A] {𝔰 : Shape} (T : 𝔰.Form A) {α β}
variable {T} {c d i j} {s g x u : T.G} {v w : 𝔰.BesselIndex → A} {a :
  Fin 𝔰.ϱ} {p q} {r : Aˣ} {S : Size T} {X Z : Matrix l 𝔰.BesselIndex A}
namespace Size
attribute [local simp] mul_sub zero_one_mem_ofSize neg_star_mem_ofSize level ite_mem ne_of_gt weylOn
  weylElem HasMatSize val_lt_of_le

lemma excerpt_mem_ofSize_mono (h : α ∈ S.ofSize i) (e : i ≤ j := by lia) :
  α ∈ S.ofSize j := by grind [S.mul_mem_ofSize h (S.zero_one_mem_ofSize (j - i)).2]

end Size

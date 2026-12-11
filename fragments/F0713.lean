-- Excerpt of grh-compact New/RealPlace/Size.lean:85 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.Size

open Matrix FI Sum Fintype MatMul Finset Fin
variable {A l n : Type} [CommRing A] [StarRing A] {𝔰 : Shape} (T : 𝔰.Form A) {α β}
variable {T} {c d i j} {s g x u : T.G} {v w : 𝔰.BesselIndex → A} {a :
  Fin 𝔰.ϱ} {p q} {r : Aˣ} {S : Size T} {X Z : Matrix l 𝔰.BesselIndex A}
namespace Size
attribute [local simp] mul_sub zero_one_mem_ofSize neg_star_mem_ofSize level ite_mem ne_of_gt weylOn
  weylElem HasMatSize val_lt_of_le

lemma excerpt_det_mem_ofSize : ∀ Z : Matrix (Fin j) _ A, j ≤ 𝔰.ϱ → S.HasMatSize 7 Z →
  Z.det ∈ S.ofSize (8 * j) := j.rec (by simp) fun _ k Z _ h ↦
  det_succ_row_zero' Z ▸ mem_ofSize_mono (S.sum_mem_ofSize (by simp; lia) fun _ ↦
  S.mul_mem_ofSize (i := 7) (by simp_all [neg_one_pow_eq_ite]) (k _ (by lia) (by tauto)))

end Size

-- Excerpt of grh-compact New/RealPlace/Size.lean:36 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.Size

open Matrix FI Sum Fintype MatMul Finset Fin
variable {A l n : Type} [CommRing A] [StarRing A] {𝔰 : Shape} (T : 𝔰.Form A) {α β}
variable {T} {c d i j} {s g x u : T.G} {v w : 𝔰.BesselIndex → A} {a :
  Fin 𝔰.ϱ} {p q} {r : Aˣ} {S : Size T} {X Z : Matrix l 𝔰.BesselIndex A}

theorem excerpt_weylRatio_inv : (weylRatio j p q : T.G)⁻¹ = weylRatio j q p := by
  have h1 : (weylRatio j p q : T.G)⁻¹ = weylRatio j q p := rfl
  exact h1


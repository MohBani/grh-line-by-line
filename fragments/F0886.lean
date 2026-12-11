-- Excerpt of grh-compact New/Filling/StableCells.lean:87 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.StableCells

open Matrix Fin Fintype Sum Function
attribute [local simp] fromBlocks_mulVec neg_mulVec comp_def
variable {F} [CommRing F] [StarRing F] {𝔰} {T : Shape.Form 𝔰 F} {j} {γ u u' : T.G}
attribute [local simp ↓] SetLike.mem_coe
variable {E} [Field E] [CMType E] {S : Filling E 𝔰}
variable {A : Type} [Field A] [StarRing A] {T : 𝔰.Form A} {σ τ :
  T.G} {p q : ℕ → Aˣ}

lemma Filling.excerpt_frameDisc_weylElem_mul (hσ : σ ∈ GT 𝔰.ϱ) N :
    let t := T.frameGram σ 𝔰.top 𝔰.top; let d := ∏ a : Fin 𝔰.ϱ, (p a).1
      frameDisc N (T.frameGram (weylElem 𝔰.ϱ p * σ).1.1) =
        d * star d * (t * star t - N ^ 2) := by simp [field, ↓frameGram_weylElem_mul hσ, frameDisc,
  leadingMinor, submatrix_diagonal, castLE_injective, prod_univ_castSucc, snoc]

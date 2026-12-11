-- Excerpt of grh-compact New/Rows/RealMatching.lean:33 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.RealMatching

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

noncomputable section
open NumberField Finset Matrix MvPolynomial Sum Fintype Function Prod Real ComplexOrder
variable {E n m a b p l : Type} [Field E] [NumberField E] [Fintype n] [Fintype m] [Fintype a]
  [Fintype b] [Fintype p] [Fintype l] (f : p ⊕ l ≃ b) (j : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
  {ι : InfinitePlace E → Type} [∀ τ, Fintype (ι τ)] {γ} (hγ : γ = fun τ ↦ (card l - card (ι τ) : ℤ))
  (τ : InfinitePlace E) (η : ∀ τ, ι τ → _)

@[simp↓] lemma excerpt_card_neg_blockSigns : card {i // blockSigns f i = -1} = card l := by
  simp [Fintype.card_subtype, card_filter, reindex_equiv f, -sum_boole]

end

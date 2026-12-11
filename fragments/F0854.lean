-- Excerpt of grh-compact New/Exchange/OneSquare.lean:29 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.OneSquare

open MeasureTheory Matrix Fintype Space WeilData
variable {E n n' n₁ n₂} [Field E] [CMType E] [Fintype n] [Fintype n'] [Fintype n₁]
  [Fintype n₂] {s s' s₁ s₂} (A' : Space E n s) {A : Space E n' s'} {U₁ : Space E n₁ s₁}
  {U₂ : Space E n₂ s₂}

lemma excerpt_apply_eq_mul_of_formRep_one {e e₁ e₂ f w} {y : A.Form e} {c c' C : ℂ} {u d l : _ →ₗ[ℂ] _} (h :
  y = c • u (U₁.formRep e₁ 1 f)) (h' : U₂.formRep e₂ 1 w = c' • d y) (H : c' * c = C) :
  l w = C * l (d (u f)) := by simp_all [smul_smul]

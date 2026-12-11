-- Excerpt of grh-compact New/Seesaw/AdmissibleComb.lean:24 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.IntegralAway

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

/-! Set-up for this proof: size bookkeeping for the data of this proof.

This file: Calculus of finite combinations tracking support, denominator and size of conjugates. -/

open Finsupp Function
variable {α α' Z Z'} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Z'] [Module ℂ Z'] (v : α → Z)

/-- The statement that z = ∑ r(x) v(x) for some finitely supported r that is admissible
(`IsAdmissibleCoeffs`) for A, n, d, p, B. -/
def IsAdmissibleComb A n d p B z := ∃ r, IsAdmissibleCoeffs A n d p B r ∧ z = r.sum fun x ↦
  (· • v x)

namespace IsAdmissibleComb

variable {v A} {A' : Set α'} {n d p B z v' d' B' z' s} (h : IsAdmissibleComb v A n d p B z)
attribute [local simp] single_apply smul_smul smul_sum IsAdmissibleCoeffs.mk

lemma of_sum {c : α → ℂ} (hc : ∀ i ∈ s, d * c i ∈ integralAway n) (hB : p → ∀ σ : ℂ ≃+* ℂ, ∑ i ∈ s,
  ‖σ (c i)‖ ≤ B) : IsAdmissibleComb v s n d p B (∑ i ∈ s, c i • v i) :=
  ⟨indicator s (fun _ ↦ c ·), by simp_all [↓sum_indicator_index, apply_ite]⟩

lemma single x (hx : x ∈ A) : IsAdmissibleComb v A n d p 1 (v x) :=
  ⟨.single x 1, by simp_all [apply_ite]⟩

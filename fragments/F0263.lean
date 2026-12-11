-- Excerpt of grh-compact New/Rows/HeckeValueHeight.lean:28 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.HeckeValueHeight

open AutChar DoubleCoset Finset Fintype IsUltrametricDist LValueData Matrix LevelPlaces
  QuotientGroup Real Submodule Data.Pair
variable {P} {D : Data P} {l : ℕ} [Fact l.Prime] {E κ n : Type} [Fintype n] {X :
  LValueData D.E n} {m}
  {q : D.Pair} {ϑ} {F : Gf D.E (Fin m) → X.auxPair.FormV} (H : q.IsFlat (Fin m)) {p q₂ q₃ : D.Pair}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
open IsMulCommutative in
/-- Let K ⊂ U(1)(𝔸_f) contain the principal level at places w_i ∈ S, with trivial stabilisers, and n
the class number. Then for some z and some weight-zero χ tame on S, the class sum of
(χs)(gz), divided by n, is ι-adically at least as large as s(1). -/
lemma excerpt_exists_twisted_classSum_ge [Field E] [CMType E] (w : κ → _) S (hS : ∀ i,
  w i ∈ S) (ι : ℂ →+* ℂ_[l]) (s : Gf E Unit → ℂ) {Γ K} (hΓ : stdRatPoints ≤ Γ) (hK : levelOf w ⊥ ≤
  K) [HasFiniteType Γ K] (a : ∀ g, classAut Γ K g = ⊥) : ∃ z, ∃ χ : tameChars S, ‖ι (s 1)‖ ≤ ‖ι
  (classSum Γ K (fun g ↦ χ.1.1.1 (detFin 1 (g * z)) * s (g * z)) / classSum Γ K 1)‖ := by
  have c u i j : (scalarFin (E := E) Unit u).1.1 i j = u := ite_eq_left rfl
  have := @ofFinite _ ‹HasFiniteType ..›.1; unfold classSum DoubleCoset.Quotient at *
  rw [show setoid Γ K = leftRel (Γ ⊔ K) by ext a; simp only [rel_iff, eq_comm, leftRel_apply,
    Γ.mem_sup, mul_left_comm a, eq_inv_mul_iff_mul_eq, mul_assoc]] at *
  choose χ k using fun ψ : AddChar (Additive _) ℂ ↦ (AutChar.exists_mem_tameChars
    (ψ.toMonoidHom.comp (map _ (Γ ⊔ K) ((scalarFin _).comp (Unitary.map ⟨.snd .., by simp⟩).1)
    (sup_le (fun _ ⟨_, h⟩ ↦ le_sup_of_le_left hΓ (mem_stdRatPoints_iff.2 fun _ _ ↦ ⟨_,
    (c ..).substr congr($h.2)⟩)) fun _ h ↦ le_sup_of_le_right hK (mem_levelOf.2 ⟨mem_Kf.2 fun _ _ ↦
    (c ..).substr h.1, by ext; simp; exact congr(reduceAt _ ⟨$(c ..), _⟩).trans (h.2 _
    (hS _))⟩))))).imp fun _ h g ↦ (h (detFin 1 g)).trans (congrArg (ψ <|
    .ofMul ⟦·⟧) (by ext; simp [G.det, U.det, Gf.atPlace, c]; rfl : _ = g))
  refine ⟨(1 : _ ⧸ Γ ⊔ K).out⁻¹, (exists_norm_finsetSum_le ⊤ _).imp' χ fun _ ↦ (·.2.trans_eq' ?_)⟩
  simp [a, ← map_sum, ← sum_div, sum_comm, ← sum_mul, AddChar.sum_apply_eq_ite, k]
  erw [mul_div_cancel_left₀]; simp

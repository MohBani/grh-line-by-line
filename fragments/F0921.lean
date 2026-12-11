-- Excerpt of grh-compact New/Exchange/CrudeModularData.lean:28 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.CrudeModularData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

section
noncomputable section
open Finset Fintype Function Ideal
attribute [local grind] Data.card_X Data.n
variable {P} {D : Data P} (ϑ : D.TameChar) {p : ℕ} [Fact p.Prime] [PadicPlace p] (σ : D.Φ)
  (Λ : Finset (FinPlace D.E)) {s} {𝔪 : Modulus (Parameters.E P s)}
lemma Data.excerpt_isLiftWeight_kappa (j : ℕ) : IsLiftWeight (D.X j) (D.X (j + 1)) D.κ ((Fintype.card
  (D.X (j + 1)) / 2 : ℕ) - D.w (j + 1) ·) (D.lastEntry j) := ⟨fun _ ↦ ⟨by grind, fun h ↦ by
    have := @Nat.not_dvd_of_lt_of_lt_mul_succ (D.t + 1) j (h - D.k)
    grind [κ]⟩, by grind, by cases j <;> simp [funext_iff, ↓card_X, n, κ, lastEntry] <;> grind⟩
end
end

section
noncomputable section
open Finset Fintype Function Ideal
attribute [local grind] Data.card_X Data.n
variable {P} {D : Data P} (ϑ : D.TameChar) {p : ℕ} [Fact p.Prime] [PadicPlace p] (σ : D.Φ)
  (Λ : Finset (FinPlace D.E)) {s} {𝔪 : Modulus (Parameters.E P s)}
abbrev Data.excerpt_homX (j : ℕ) := (stdSpace D.E (D.X j)).hom (stdSpace _ (D.X (j + 1)))
end
end

section
noncomputable section
open Finset Fintype Function Ideal
attribute [local grind] Data.card_X Data.n
variable {P} {D : Data P} (ϑ : D.TameChar) {p : ℕ} [Fact p.Prime] [PadicPlace p] (σ : D.Φ)
  (Λ : Finset (FinPlace D.E)) {s} {𝔪 : Modulus (Parameters.E P s)}
def Data.excerpt_liftKernel (j : ℕ) : Kernel _ (D.X (j + 1)) D.κ (D.lastEntry j)
  (D.lastEntry (j + 1)) (D.columnLevel j) (D.homX j).finitePart := by
  obtain h : (D.chainChar ϑ j.succ).HasWeight .. := D.hasWeight_liftChar
  apply thetaKernel (D.isLiftWeight_kappa j) (star ↑D.piG * P.jetScale D.s)
    (by convert h.hasWeight_rankTwist (n := D.X j); grind [lastEntry]) h.hasWeight_rankTwist
end
end

section
noncomputable section
open Finset Fintype Function Ideal
attribute [local grind] Data.card_X Data.n
variable {P} {D : Data P} (ϑ : D.TameChar) {p : ℕ} [Fact p.Prime] [PadicPlace p] (σ : D.Φ)
  (Λ : Finset (FinPlace D.E)) {s} {𝔪 : Modulus (Parameters.E P s)}
abbrev Data.excerpt_Translations := ∀ j, D.X (j + 1) × D.X j → 𝔸f D.E
end
end

section
noncomputable section
open Finset Fintype Function Ideal
attribute [local grind] Data.card_X Data.n
variable {P} {D : Data P} (ϑ : D.TameChar) {p : ℕ} [Fact p.Prime] [PadicPlace p] (σ : D.Φ)
  (Λ : Finset (FinPlace D.E)) {s} {𝔪 : Modulus (Parameters.E P s)}
def Data.excerpt_translateDatum (x : D.Translations) j :=
  (homX j).heisFinPart (x j) ⟨P.intVacuum _, SMulMemClass.smul_mem _ (by simp)⟩
end
end

section
noncomputable section
open Finset Fintype Function Ideal
attribute [local grind] Data.card_X Data.n
variable {P} {D : Data P} (ϑ : D.TameChar) {p : ℕ} [Fact p.Prime] [PadicPlace p] (σ : D.Φ)
  (Λ : Finset (FinPlace D.E)) {s} {𝔪 : Modulus (Parameters.E P s)}
abbrev Data.excerpt_chainComb (Ψ : D.Translations →₀ ℂ) (Φ : _ → ∀ _, _) j := Ψ.sum fun x ↦
  (· • chain (liftKernel ϑ) (Φ x) j)
end
end

section
noncomputable section
open Finset Fintype Function Ideal
attribute [local grind] Data.card_X Data.n
variable {P} {D : Data P} (ϑ : D.TameChar) {p : ℕ} [Fact p.Prime] [PadicPlace p] (σ : D.Φ)
  (Λ : Finset (FinPlace D.E)) {s} {𝔪 : Modulus (Parameters.E P s)}
def Data.excerpt_Bμ Ψ := D.restrictToY ∘ₗ chainComb ϑ Ψ translateDatum _ ∘ₗ D.Column.subtype
end
end

section
noncomputable section
open Finset Fintype Function Ideal
attribute [local grind] Data.card_X Data.n
variable {P} {D : Data P} (ϑ : D.TameChar) {p : ℕ} [Fact p.Prime] [PadicPlace p] (σ : D.Φ)
  (Λ : Finset (FinPlace D.E)) {s} {𝔪 : Modulus (Parameters.E P s)}
lemma excerpt_span_piGBar (D : Data P) : .span {D.piGBar} = ∏ i, (D.chosen i).1 := by
  ext; simpa [mem_prod_finPlace_iff D.isConjApart_chosen.1, mem_span_singleton,
    ← dvd_iff_Ô D.piGBar_ne_zero, D.range_chosen, dvd_iff_reduceAt_eq_zero fun h ↦
    (D.isChosen_iff.1 h).rec fun _ ↦ (Parameters.intValuation_eq_of_mul_star (D.g_modEq_one _) ·.2
    D.exists_cofactor h)] using! Set.forall_mem_range (f := D.chosen)
end
end

section
noncomputable section
open Finset Fintype Function Ideal
attribute [local grind] Data.card_X Data.n
variable {P} {D : Data P} (ϑ : D.TameChar) {p : ℕ} [Fact p.Prime] [PadicPlace p] (σ : D.Φ)
  (Λ : Finset (FinPlace D.E)) {s} {𝔪 : Modulus (Parameters.E P s)}
def Data.excerpt_inducedPlace := placeOfEmb (ιₚ.comp (Φ σ))
end
end

section
noncomputable section
open Finset Fintype Function Ideal
attribute [local grind] Data.card_X Data.n
variable {P} {D : Data P} (ϑ : D.TameChar) {p : ℕ} [Fact p.Prime] [PadicPlace p] (σ : D.Φ)
  (Λ : Finset (FinPlace D.E)) {s} {𝔪 : Modulus (Parameters.E P s)}
structure Data.excerpt_IsMarked where
  star_notMem : ∀ l ∈ Λ, star l ∉ Λ
  served : Λ.Nonempty → D.IsServed p
  served_top : ∀ l ∈ Λ, ∃ τ ∈ D.tops, inducedPlace τ = l
  nonsplit : D.IsSmallNonsplit p
end
end

section
noncomputable section
open Finset Fintype Function Ideal
attribute [local grind] Data.card_X Data.n
variable {P} {D : Data P} (ϑ : D.TameChar) {p : ℕ} [Fact p.Prime] [PadicPlace p] (σ : D.Φ)
  (Λ : Finset (FinPlace D.E)) {s} {𝔪 : Modulus (Parameters.E P s)}
structure Data.excerpt_IsFullMark extends D.IsMarked Λ where
  cover : ∀ τ ∈ D.tops, inducedPlace τ ∈ Λ ∨ star (inducedPlace τ) ∈ Λ
end
end

section
noncomputable section
open Finset Fintype Function Ideal
attribute [local grind] Data.card_X Data.n
variable {P} {D : Data P} (ϑ : D.TameChar) {p : ℕ} [Fact p.Prime] [PadicPlace p] (σ : D.Φ)
  (Λ : Finset (FinPlace D.E)) {s} {𝔪 : Modulus (Parameters.E P s)}
abbrev Data.excerpt_integralColumns :=
  (integralFormsAt D.Column 1).comap (D.Column.subtype.restrictScalars _)
end
end

section
noncomputable section
open Finset Fintype Function Ideal
attribute [local grind] Data.card_X Data.n
variable {P} {D : Data P} (ϑ : D.TameChar) {p : ℕ} [Fact p.Prime] [PadicPlace p] (σ : D.Φ)
  (Λ : Finset (FinPlace D.E)) {s} {𝔪 : Modulus (Parameters.E P s)}
abbrev Data.excerpt_evenPlaces : Finset D.Φ := {σ | inducedPlace σ ∈ Λ}
end
end

section
noncomputable section
open Finset Fintype Function Ideal
attribute [local grind] Data.card_X Data.n
variable {P} {D : Data P} (ϑ : D.TameChar) {p : ℕ} [Fact p.Prime] [PadicPlace p] (σ : D.Φ)
  (Λ : Finset (FinPlace D.E)) {s} {𝔪 : Modulus (Parameters.E P s)}
def Data.excerpt_markExponent l := D.a * #{τ ∈ D.tops | inducedPlace τ = l}
end
end

section
noncomputable section
open Finset Fintype Function Ideal
attribute [local grind] Data.card_X Data.n
variable {P} {D : Data P} (ϑ : D.TameChar) {p : ℕ} [Fact p.Prime] [PadicPlace p] (σ : D.Φ)
  (Λ : Finset (FinPlace D.E)) {s} {𝔪 : Modulus (Parameters.E P s)}
def Data.excerpt_lowColumns j τ := ∑ h ∈ range (D.n (j + 1)), ite (h = 1) 0 (D.κ τ h)
end
end

section
noncomputable section
open Finset Fintype Function Ideal
attribute [local grind] Data.card_X Data.n
variable {P} {D : Data P} (ϑ : D.TameChar) {p : ℕ} [Fact p.Prime] [PadicPlace p] (σ : D.Φ)
  (Λ : Finset (FinPlace D.E)) {s} {𝔪 : Modulus (Parameters.E P s)}
def Data.excerpt_lowBoxes j τ := ∑ h ∈ range (D.n (j + 1)), h * ite (h = 1) 0 (D.κ τ h)
end
end

section
noncomputable section
open Finset Fintype Function Ideal
attribute [local grind] Data.card_X Data.n
variable {P} {D : Data P} (ϑ : D.TameChar) {p : ℕ} [Fact p.Prime] [PadicPlace p] (σ : D.Φ)
  (Λ : Finset (FinPlace D.E)) {s} {𝔪 : Modulus (Parameters.E P s)}
attribute [local simp↓] absNorm_span_natCast NumberField.RingOfIntegers.rank
  finrank_eq_two_mul_card_infinitePlace pow_mul
variable {n n' : Type} [Fintype n] [Fintype n'] {𝔪 : Modulus (Parameters.E P s)} {Ψ :
  Matrix n' n 𝔪.ResRing → ℂ}
lemma Parameters.excerpt_smul_vacuumDatum_mem_standardData {N q l : ℕ} [Fact l.Prime] [PadicPlace l] (hd :
  ↑(q * N) ∈ 𝔪.ideal) (hΨ : ∀ x, Ψ x ∈ integralAway q) (hl : l.Coprime q) :
  ((N ^ (2 * numInfPlaces (P.E s) * Fintype.card (n' × n)) : ℕ) : ℂ) • P.vacuumScale s ^
  Fintype.card (n' × n) • (vacuumDatum (stdSpace ..) (stdSpace ..) 𝔪 Ψ).1 ∈ standardData _ N := by
  simpa [intVacuum, comp_def, vacuumDatum] using (isAdmissibleComb_name (g := N) (u :=
    intVacuum _) _ _ (by grind [mul_comm]) (hΨ <| vecToMat ·) le_ciSup rfl).smul_mem (M :=
    standardData ..) hl fun y x ↦ Submodule.subset_span ⟨y, by simpa [integralAfter] using
    (x · · ∘ IsPrime.notMem_of_isCoprime_of_mem hl.cast), by simp [intVacuum]⟩
end
end

section
noncomputable section
open Finset Fintype Function Ideal
attribute [local grind] Data.card_X Data.n
variable {P} {D : Data P} (ϑ : D.TameChar) {p : ℕ} [Fact p.Prime] [PadicPlace p] (σ : D.Φ)
  (Λ : Finset (FinPlace D.E)) {s} {𝔪 : Modulus (Parameters.E P s)}
attribute [local simp↓] absNorm_span_natCast NumberField.RingOfIntegers.rank
  finrank_eq_two_mul_card_infinitePlace pow_mul
variable {n n' : Type} [Fintype n] [Fintype n'] {𝔪 : Modulus (Parameters.E P s)} {Ψ :
  Matrix n' n 𝔪.ResRing → ℂ}
lemma Parameters.excerpt_isAdmissibleComb_vacuumDatum M (hM : ∀ (σ : ℂ ≃+* ℂ) x, ‖σ (Ψ x)‖ ≤ M) :
    IsAdmissibleComb (Space.finHeisOp _ · (intVacuum _)) .univ 0 0 True (Fintype.card (n' × n →
  𝔪.ResRing) * M)
  (P.vacuumScale s ^ Fintype.card (n' × n) • (vacuumDatum (stdSpace ..) (stdSpace ..) 𝔪 Ψ).1) := by
  erw [← map_smul]
  exact .bind (isAdmissibleComb_name (g := 0) _ _ (by simp) (fun _ _ ⟨p⟩ ↦ by aesop) (fun _ _ ↦ by
    grw [comp_def, hM]) rfl) 1 1 (by simp [IsAdmissibleComb.single, intVacuum])
end
end


-- Excerpt of grh-compact New/Filling/Setup.lean:82 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.BesselSystem
import Lib.Adelic.Transference.MassBasic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Letters of this folder: f = (e₁, …, e_ϱ, z) is the frame, Z(γ) = (h(f_j, γf_l)), κ indexes X₀; 𝖴,
𝖴⁰, H, S are
`besselU`, `besselU0`, `besselH`, `besselS`; Gq = 𝖦 = `GRes`; standing hypotheses: `IsAdmissible`.
This file: Data record for filling, size hypotheses, names for groups, terms, amplitudes and
constants. -/

noncomputable section

open Finset Set NumberField MeasureTheory Matrix Real Fintype Fin Complex Classical Valued


variable (E : Type) [Field E] [CMType E] (𝔰 : Shape)

/-- The data of the filling theorem over E: a split prime N = ππ̄, two other primes with chosen
places above them, a generator ϖ of the different, a free level Kc, and Bessel systems at
infinity. -/
structure Filling where
  (N : ℕ) (levelPrime : _ → ℕ) (piBar : (𝔸f E)ˣ) (ϖ : 𝓞 E) (b) chosenPlaces : Fin 2 → Set (FinPlace E)
  [fintypeChosen (i) : Fintype (chosenPlaces i)]
  (columnLevel) (aut_columnLevel (g) : classAut (stdSpace E 𝔰.κ).Γf columnLevel g = ⊥) [hasFiniteType_columnLevel : IsLevel columnLevel]
  besselSys : InfinitePlace E → BesselSystem 𝔰 b (numInfPlaces E)
  piBar_mul_star : piBar * star piBar.1 = N
  N_prime : N.Prime
  N_split (w : FinPlace E) : v (piBar.1 w) = 1 ∨ w.q = N ∧ v (piBar.1 (star w)) = 1
  piBar_mem : ↑piBar ∈ Ô E
  levelPrime_prime i : (levelPrime i).Prime ∧ levelPrime i ≠ N
  le_levelPrime i : b ^ 10 ≤ levelPrime i
  levelPrime_le i : levelPrime i ≤ b ^ 11
  chosenPlaces_q i : ∀ w ∈ chosenPlaces i, w.q = levelPrime i
  chosenPlaces_injective : (·.2.1 : (Σ i, chosenPlaces i) → _).Injective
  star_notMem_chosenPlaces {i j w} : w ∈ chosenPlaces i → star w ∉ chosenPlaces j
  g_dvd_iff r : ↑(levelPrime 0 * levelPrime 1) ∣ r ↔ ∀ p : Σ i, chosenPlaces i, reduceAt p.2 r = 0 ∧ reduceAt p.2.1 (star r) = 0
  card_chosenPlaces i : card (chosenPlaces i) = numInfPlaces E
  star_ϖ : star ϖ = -ϖ
  span_ϖ : differentIdeal ℤ _ = .span {ϖ}
  /-- The rank ϱ is at least 10⁵. -/
  ϱ_le : 10 ^ 5 ≤ 𝔰.ϱ
  pow_six_le : 2⁻¹ ^ 𝔰.ϱ ≤ b⁻¹ ^ 6
  degree_le : (𝔰.ϱ + 1) * Module.finrank ℚ E ≤ 2 ^ (2 * 𝔰.ϱ)
  pow_le_k : 1000 * (2 * 𝔰.ϱ + 2) ^ 9 ≤ 𝔰.k
  ϱ_le_k : 1000 * (2 * 𝔰.ϱ + 2) ≤ 𝔰.k
  k_le_f : 𝔰.k ≤ numInfPlaces E
  size_le : (200 * (numInfPlaces E * 𝔰.k) * rootDiscr E) ^ 1000 ≤ b
  f_le_b : numInfPlaces E ≤ b / 1000
  k_le_b : 𝔰.k ≤ b
  rd_le_b : rootDiscr E ≤ b
  succ_le_b : ↑(𝔰.ϱ + 1) ≤ b
  thousand_le_b : 1000 ≤ b
  one_le_b : 1 ≤ b
  g_le_b_pow : ↑(levelPrime 0 * levelPrime 1) ≤ b ^ 23
  le_g : b ^ 19 ≤ ↑(levelPrime 0 * levelPrime 1)
  le_N : (5 : ℝ) ≤ N
  pow_chain : 10 ^ 10 * 𝔰.n ^ 4 ≤ 𝔰.n ^ 6 ∧ 3 * 𝔰.n ^ 6 + 12 ≤ 𝔰.n ^ 7 ∧ 𝔰.n ^ 7 ≤ 𝔰.k

variable {E 𝔰} (S : Filling E 𝔰) (R : Type) [CommRing R]

namespace Filling


attribute [instance] fintypeChosen hasFiniteType_columnLevel

attribute [scoped simp] Nat.Prime.ne_zero N_prime levelPrime_prime

/-- The natural number g = q₀q₁, the product of the two primes of the data. -/
abbrev g := S.levelPrime 0 * S.levelPrime 1

/-- For a commutative ring R, the diagonal Gram matrix over R of X₀ ⊕ Ez in the standard basis:
1 on κ and −N at z. -/
abbrev ratMiddle := 𝔰.middleGram (S.N : R)

/-- For a commutative ring R, the Gram matrix over R of X₀ ⊕ Ez in the lattice basis, where
e_{k₀} is replaced by e_{k₀}/π̄ + z/N. -/
abbrev latMiddle := latMiddleGram 𝔰 (S.N : R)

/-- For a commutative ring R with involution, the unitary group over R of the form made of ϱ
hyperbolic pairs and the middle Gram matrix `Filling.ratMiddle`. -/
abbrev G [StarRing R] := (S.ratMiddle R).G

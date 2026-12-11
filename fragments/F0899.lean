-- Excerpt of grh-compact New/Data/AdmissibleData.lean:15 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.AdmissibleData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

section
noncomputable section
open Set NumberField Real
def Parameters.excerpt_c P := (exists_isJetConjugate_generator P).choose + (2 * P.d + 6) +
  (P.N₀ + |chowlaSelbergConst P.d| + ∑ w ∈ primitiveRoots
  P.N₀ ℂ, |‖(Polynomial.cyclotomic P.N₀ ℂ).derivative.eval w‖.log|)
end
end

section
noncomputable section
open Set NumberField Real
structure excerpt_Data (P : Parameters) where
  /-- `logX = log x`, `logB = log b`, `logX₁ = log x₁`: the sizes are chosen on the logarithmic
  scale. -/
  (logX logB logX₁ : ℝ) (s m r : ℕ) s_le : s ≤ 32 * logX
  thick : Finset _
  g : Fin 2 → ℕ
  piG : 𝓞 P.K
  scale : 1e12 * P.c ≤ log logB ∧ 100 * log logB ≤ logX ∧ 1e6 * logX ≤ logX₁ ∧ 1e6 * logX₁ ≤ logB ∧
    6 * log logX₁ ≤ log logB
  m_mem : ↑m ∈ Icc (exp (logX / 2)) (2 * exp (logX / 2))
  r_mem : ↑r ∈ Icc (exp (5 * logX)) (3 * exp (5 * logX))
  m_pow : ∃ e, m = 2 ^ (e + 1) ∧ s = (e + 1) * 22
  r_pow : ∃ e, r = 3 ^ (e + 1)
  thick_eq_neg_one_mod {m} (d : m ∣ P.N₁ s) : m ∣ P.N₀ * 3 ^ (.log 3 s + 5) → ∀ σ ∈ thick, P.placeClass d σ = -1
  three_term : let φ := P.placeClass P.two_pow_dvd_N₁; ∀ i j, 0 < i → i < j → j ≤ 324 * s →
         ∀ σ ∈ thick, ∀ τ ∈ thick, ∀ ρ ∈ thick, φ (τ / σ) ^ j = φ (ρ / σ) ^ i → φ (τ / σ) = 1
  g_prime i : (g i).Prime
  g_modEq_one i : g i ≡ 1 [MOD P.N₁ s * P.d]
  dvd_g_sub_one i : P.Mω s ^ 2 ∣ g i - 1
  g_injective : g.Injective
  g_mem i : ↑(g i) ∈ Icc (exp logB ^ 10) (exp logB ^ 11)
  norm_piG : piG * star piG = g 0 * g 1
  exists_prime_window : ∀ U ∈ Icc (100 * logB) (2 ^ s), ∃ p, p.Prime ∧ p ≡ 1 [MOD P.Mω s ^ 2] ∧
    log p ∈ Icc U (U + √logB)
end
end

section
noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)
abbrev excerpt_x := D.logX.exp
end Data
end
end

section
noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)
abbrev excerpt_x₁ := D.logX₁.exp
end Data
end
end

section
noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)
abbrev excerpt_b := D.logB.exp
end Data
end
end

section
noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)
abbrev excerpt_f := numInfPlaces D.E
end Data
end
end

section
noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)
protected abbrev excerpt_cycloConductor := D.N₁ * P.d
end Data
end
end

section
noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)
abbrev excerpt_rootDisc := rootDiscr D.E
end Data
end
end

section
noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)
def excerpt_t := 5 * D.r
end Data
end
end

section
noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)
def excerpt_roundUp := D.N₁ * ⌈y / D.N₁⌉₊
end Data
end
end

section
noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)
def excerpt_h₂ := D.r ^ 8
end Data
end
end

section
noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)
def excerpt_reducedHalfGap := D.h₂ - (D.t + 1) / 2
end Data
end
end

section
noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)
def excerpt_a := D.roundUp (D.x * D.b)
end Data
end
end

section
noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)
def excerpt_b₁ := D.roundUp (D.a / D.x)
end Data
end
end

section
noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)
def excerpt_b₂ := D.roundUp (D.a / D.x₁)
end Data
end
end

section
noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)
def excerpt_n := D.k + j * (D.t + 1)
end Data
end
end

section
noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)
abbrev excerpt_posRank := D.k + j - 1
end Data
end
end

section
noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)
def excerpt_gProd := D.g 0 * D.g 1 deriving NeZero
end Data
end
end

section
noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)
def excerpt_tops : Finset D.Φ := {τ | P.placeClass (P.N₀.dvd_mul_right _) τ = 1}
end Data
end
end

section
noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)
def excerpt_w (σ : D.Φ) := ite (σ ∈ D.thick) D.b₁ D.b₂ + j * D.h + D.h₂
end Data
end
end

section
noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)
def excerpt_nominalWeight (σ : D.Φ) := D.a / ite (σ ∈ D.thick) D.x D.x₁
end Data
end
end

section
noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)
def excerpt_primeSum σ := ∑ ν ∈ .Icc 1 D.a,
  lambdaClass P.d 1 ν * (y / ν - D.nominalWeight (D.placeOfInt (-ν) * σ))⁺
end Data
end
end

section
noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)
abbrev excerpt_budget := D.f * D.a * D.logB ^ 3
end Data
end
end

section
noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)
def excerpt_jetSize := log (Nat.factorial j) - j * (P.bigOmega D.s / D.gProd).log
end Data
end
end

section
noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)
def excerpt_dirCost := ∑ σ, (D.jetSize (D.w 0 σ) - D.primeSum (D.nominalWeight σ) σ)
end Data
end
end


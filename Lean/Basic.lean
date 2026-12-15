import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Basic

open MeasureTheory ProbabilityMeasure

variable {d : ℕ} [Fact (0 < d)]

abbrev Sphere := {x : EuclideanSpace ℝ (Fin d) // ‖x‖ = 1}

noncomputable def energy (f : ℝ → ℝ) (μ : ProbabilityMeasure Sphere) : ℝ :=
  ∫ x, ∫ y, f (⟨x.val, y.val⟩) ∂μ.toMeasure ∂μ.toMeasure

theorem finite_replacement_poly_correlation (P : Polynomial ℝ) (k : ℕ) (hk : P.degree = k) (hkpos : 0 < k)
    (a b : ℕ) (hab : Nat.Coprime a b) (μ : ProbabilityMeasure Sphere)
    (hmin : IsMinimizer energy (fun t => |P.eval t| ^ ((a : ℝ) / b)) μ) :
    ∃ ν : ProbabilityMeasure Sphere, IsMinimizer energy (fun t => |P.eval t| ^ ((a : ℝ) / b)) ν ∧
      (ν.toMeasure).support.Finite ∧
      (ν.toMeasure).support.ncard ≤ Nat.choose (d + 2 * a * k - 1) (2 * a * k) +
        Nat.choose (d + 2 * a * k - 2) (2 * a * k - 1) := by
  sorry

def multiplicitySensitive (b d e : ℕ) (ζ : ℝ) : Prop :=
  if ζ = 0 then b / Nat.gcd b e ≥ d else b / Nat.gcd b e ≥ d + 1

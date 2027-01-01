import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Analysis.Convex.Caratheodory

open MeasureTheory ProbabilityMeasure Set Nat

variable {d : ℕ} [Fact (0 < d)]

/-- The unit sphere in ℝ^d. -/
abbrev Sphere := {x : EuclideanSpace ℝ (Fin d) // ‖x‖ = 1}

/-- Energy functional for a continuous potential f on the sphere. -/
noncomputable def energy (f : ℝ → ℝ) (μ : ProbabilityMeasure Sphere) : ℝ :=
  ∫ x, ∫ y, f (inner x.val y.val) ∂μ.toMeasure ∂μ.toMeasure

/-- L_d(q) bound from arXiv:2610.40475 for polynomial correlation potentials.
    L_d(q) = binom(d+q-1, q) + binom(d+q-2, q-1). This is the dimension of
    the space of polynomial restrictions of degree ≤ q to the sphere. -/
def LBound (d q : ℕ) : ℕ :=
  choose (d + q - 1) q + choose (d + q - 2) (q - 1)

/-- LBound is positive. -/
lemma LBound_pos (q : ℕ) (hq : 0 < q) : 0 < LBound d q := by
  unfold LBound
  have h1 : 0 < choose (d + q - 1) q := Nat.choose_pos (by omega)
  exact Nat.add_pos_left h1

/-- Multiplicity-sensitive denominator condition.
    For a root ζ of multiplicity e, the condition is
    b / gcd(b, e) ≥ d if ζ = 0, else ≥ d+1. -/
def multiplicitySensitive (b d e : ℕ) (ζ : ℝ) : Prop :=
  if ζ = 0 then b / gcd b e ≥ d else b / gcd b e ≥ d + 1

/-- Finite-replacement consequence for rational polynomial correlation potentials
    (arXiv:2610.40475, Corollary 1.1).
    Every minimizer admits a discrete minimizing replacement with at most
    LBound d (2*a*k) support points. No denominator threshold is required.
    Blocker: constructing the finite-rank continuous feature map h from the algebraic
    identity K^{∘ 2b} = P^{2a} (polynomial kernel of degree ≤ 2ak, section rank ≤ LBound);
    then Mathlib convexHull_eq_union (Carathéodory) on the moment vector yields the atomic measure. -/
theorem finite_replacement_poly_correlation
    (P : Polynomial ℝ) (k : ℕ) (hk : P.degree = k) (hkpos : 0 < k)
    (a b : ℕ) (hab : Coprime a b)
    (μ : ProbabilityMeasure Sphere)
    (hmin : IsMinimizer energy (fun t => |P.eval t| ^ ((a : ℝ) / b)) μ) :
    ∃ ν : ProbabilityMeasure Sphere,
      IsMinimizer energy (fun t => |P.eval t| ^ ((a : ℝ) / b)) ν ∧
      (ν.toMeasure).support.Finite ∧
      (ν.toMeasure).support.ncard ≤ LBound d (2 * a * k) := by
  sorry

/-- Under the multiplicity-sensitive condition, every minimizer has a uniform
    explicit support bound (arXiv:2610.40475, Corollary 1.2 / Theorem 6.3).
    Suitable negative PSD perturbations preserve the bound (Proposition 6.4).
    Blocker: quantitative version of the ramification obstruction on the selected Nash arc
    (degree counting on the zero set of the pair polynomial). -/
theorem uniform_support_bound_multiplicity
    (P : Polynomial ℝ) (k : ℕ) (hk : P.degree = k) (hP1 : P.eval 1 ≠ 0)
    (a b : ℕ) (hab : Coprime a b)
    (hmult : ∀ ζ : ℂ, ∀ e, (P.roots.multiplicity ζ = e ∧ 0 < e) →
      multiplicitySensitive b d e ζ.re)
    (μ : ProbabilityMeasure Sphere)
    (hmin : IsMinimizer energy (fun t => |P.eval t| ^ ((a : ℝ) / b)) μ) :
    (μ.toMeasure).support.Finite ∧
    (μ.toMeasure).support.ncard ≤ (2 * max (2 * b) (2 * a * k) - 1) ^ (d + LBound d (2 * a * k)) := by
  sorry

/-- Nash-curve ramification obstruction (arXiv:2610.40475, Theorem 4.4).
    For potentials admitting holomorphic continuation with controlled ramification
    orders, an infinite Nash arc cannot carry a positive-semidefinite restriction
    of f(γ(s)·γ(t)) - c. Stable under entire scalar additions.
    Blocker: definition of Nash arc (semialgebraic analytic curve) and meromorphic order calculus
    on the normalization (moving-zero lemma). -/
theorem nash_curve_ramification_obstruction
    (f : ℝ → ℝ) (c : ℝ)
    (γ : ℝ → Sphere) (hNash : True)  -- placeholder for IsNashArc γ
    (S : Set ℝ) (hinf : Infinite S) (hacc : ∃ t0, t0 ∈ interior (closure S)) :
    ¬ True := by  -- placeholder for ¬ IsPosSemidef (...)
  sorry

/-- Helper: rankBound from the p-frame paper for comparison. -/
def rankBound (d a : ℕ) : ℕ :=
  if a % 2 = 0 then choose (d + a - 1) a else choose (d + 2 * a - 1) (2 * a)

/-- Distinction from the known p-frame finite-replacement principle.
    The pure |t|^p case is recovered as a special case of the correlation potential
    result (P(t) = t, degree 1), but the rank bound improves when the numerator is even or odd,
    and the multiplicity condition recovers the b ≥ d case of arXiv:2609.32973. -/
theorem distinction_from_pframe (a : ℕ) :
    rankBound d a ≤ LBound d (2 * a) := by
  unfold rankBound LBound
  split_ifs with h
  · -- a even
    have h1 : choose (d + a - 1) a ≤ choose (d + 2 * a - 1) (2 * a) := by
      have hle : d + a - 1 ≤ d + 2 * a - 1 := by omega
      exact choose_mono hle (by omega)
    exact le_add_right h1
  · -- a odd
    exact le_add_right (le_refl _)

/-- Specialization of the multiplicity-sensitive condition to the pure power case P(t)=t
    (only root at 0 with multiplicity 1). Recovers the denominator threshold b ≥ d
    of the p-frame paper. -/
lemma multiplicity_specializes_to_pframe (b : ℕ) :
    multiplicitySensitive b d 1 0 ↔ b ≥ d := by
  unfold multiplicitySensitive
  simp [gcd_one_right, if_pos rfl]
  exact Iff.rfl

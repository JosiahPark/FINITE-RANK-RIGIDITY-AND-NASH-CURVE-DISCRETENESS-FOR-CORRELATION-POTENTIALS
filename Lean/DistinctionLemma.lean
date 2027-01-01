import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.GCD.Basic

open Nat

/-- Rank bound for p-frame (from arXiv:2609.32973). -/
def rankBound (d a : ℕ) : ℕ :=
  if a % 2 = 0 then choose (d + a - 1) a else choose (d + 2 * a - 1) (2 * a)

/-- LBound for correlation potentials of degree k=1 (i.e., |t|^p). -/
def LBound1 (d a : ℕ) : ℕ :=
  choose (d + 2 * a - 1) (2 * a) + choose (d + 2 * a - 2) (2 * a - 1)

/-- The correlation potential bound is at least as large as the specialized p-frame bound.
    This distinguishes the general finite-replacement from the improved p-frame case. -/
lemma distinction_bound (d a : ℕ) (hd : 0 < d) :
    rankBound d a ≤ LBound1 d a := by
  unfold rankBound LBound1
  split_ifs with h
  · -- a even: choose(d+a-1, a) ≤ choose(d+2a-1, 2a)
    have h1 : choose (d + a - 1) a ≤ choose (d + 2 * a - 1) (2 * a) := by
      have hle : d + a - 1 ≤ d + 2 * a - 1 := by omega
      exact choose_mono hle (by omega)
    exact le_add_right h1
  · -- a odd: equality on the first term, second ≥ 0
    exact le_add_right (le_refl _)

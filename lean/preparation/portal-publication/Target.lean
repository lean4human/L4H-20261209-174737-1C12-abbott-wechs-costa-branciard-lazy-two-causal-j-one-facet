import Mathlib

open Finset
open scoped BigOperators

/-- The first group is nonempty and proper. Its joint output depends only on its input,
and an output bit can be one only where the input bit is one. -/
def AbbottWechsCostaBranciard.IsLazyTwoCausalStrategy {n : ℕ}
    (k : Finset (Fin n)) (f : Finset (Fin n) → Finset (Fin n)) : Prop :=
  k.Nonempty ∧ k ≠ univ ∧ (∀ t, f t ⊆ t) ∧
    ∀ t u, t ∩ k = u ∩ k → f t ∩ k = f u ∩ k

/-- The conditional table of the deterministic response function f. -/
noncomputable def AbbottWechsCostaBranciard.deterministicTable {n : ℕ}
    (f : Finset (Fin n) → Finset (Fin n)) : Finset (Fin n) → Finset (Fin n) → ℝ :=
  fun t a => if f t = a then 1 else 0

/-- The real convex hull of the deterministic lazy two-causal tables. -/
def AbbottWechsCostaBranciard.twoCausalPolytope (n : ℕ) :
    Set (Finset (Fin n) → Finset (Fin n) → ℝ) :=
  convexHull ℝ {p | ∃ k f, AbbottWechsCostaBranciard.IsLazyTwoCausalStrategy k f ∧
    p = AbbottWechsCostaBranciard.deterministicTable f}

/-- Equation (10) in lazy coordinates. At input support k the outputs outside k are zero. -/
noncomputable def AbbottWechsCostaBranciard.jOne {n : ℕ}
    (p : Finset (Fin n) → Finset (Fin n) → ℝ) : ℝ :=
  (∑ k with k.Nonempty ∧ k ≠ univ, p k k) - p univ univ

/-- Validity and affine codimension one of the equality face for every n ≥ 2. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∀ p ∈ AbbottWechsCostaBranciard.twoCausalPolytope n,
      0 ≤ AbbottWechsCostaBranciard.jOne p) ∧
    Module.finrank ℝ (vectorSpan ℝ (AbbottWechsCostaBranciard.twoCausalPolytope n ∩
      {p | AbbottWechsCostaBranciard.jOne p = 0})) + 1 =
        Module.finrank ℝ (vectorSpan ℝ (AbbottWechsCostaBranciard.twoCausalPolytope n))

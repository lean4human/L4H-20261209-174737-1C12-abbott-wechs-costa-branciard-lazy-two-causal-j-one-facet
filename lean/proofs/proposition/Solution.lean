-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.Contextuality.LazyTwoCausalJOneFacet

open D5.S3.Quantum.Contextuality.LazyTwoCausalJOneFacet
  (IsLazyTwoCausalStrategy twoCausalPolytope jOne result)
open D5.S3.TotalVariation.Equality.FiberwiseEqualDistanceLift (labelKernel)

theorem wishpool_solution : wishpool_target_prop := by
  have hTable {n : ℕ} (f : Finset (Fin n) → Finset (Fin n)) :
      AbbottWechsCostaBranciard.deterministicTable f = labelKernel f := by
    funext t a
    by_cases h : f t = a <;>
      simp [AbbottWechsCostaBranciard.deterministicTable, labelKernel, h]
  have hPolytope (n : ℕ) :
      AbbottWechsCostaBranciard.twoCausalPolytope n = twoCausalPolytope n := by
    unfold AbbottWechsCostaBranciard.twoCausalPolytope twoCausalPolytope
    apply congrArg (convexHull ℝ : Set (Finset (Fin n) → Finset (Fin n) → ℝ) → _)
    apply Set.ext
    intro p
    simp only [Set.mem_setOf_eq, AbbottWechsCostaBranciard.IsLazyTwoCausalStrategy,
      IsLazyTwoCausalStrategy, hTable]
  have hJOne (n : ℕ) : @AbbottWechsCostaBranciard.jOne n = @jOne n := by
    funext p
    unfold AbbottWechsCostaBranciard.jOne jOne
    apply congrArg (fun s : ℝ => s - p Finset.univ Finset.univ)
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    apply Finset.ext
    intro k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro n hn
  rw [hPolytope n, hJOne n]
  exact result n hn

-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.Contextuality.LazyTwoCausalJOneFacet

open D5.S3.Quantum.Contextuality.LazyTwoCausalJOneFacet
  (IsLazyTwoCausalStrategy twoCausalPolytope jOne claim result)
open D5.S3.TotalVariation.Equality.FiberwiseEqualDistanceLift (labelKernel)

theorem wishpool_solution : wishpool_target_prop := by
  have hTable {n : ℕ} (f : Finset (Fin n) → Finset (Fin n)) :
      AbbottWechsCostaBranciard.deterministicTable f = labelKernel f := by
    funext t a
    by_cases h : f t = a <;>
      simp [AbbottWechsCostaBranciard.deterministicTable, labelKernel, h]
  simpa only [wishpool_target_prop, AbbottWechsCostaBranciard.IsLazyTwoCausalStrategy,
    AbbottWechsCostaBranciard.twoCausalPolytope, AbbottWechsCostaBranciard.jOne,
    hTable, claim, IsLazyTwoCausalStrategy, twoCausalPolytope, jOne] using result

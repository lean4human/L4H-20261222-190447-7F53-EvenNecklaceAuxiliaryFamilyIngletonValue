import PairHistogram

open scoped BigOperators

theorem extendWeights_scale {k : ℕ} (p : Fin k → ℝ) (m : ℝ) (i : ℕ) :
    extendWeights k (fun j => m*p j) i = m * extendWeights k p i := by
  unfold extendWeights
  split <;> simp

theorem extendWeights_sum_range {k : ℕ} (p : Fin k → ℝ) :
    (∑ i ∈ Finset.range k, extendWeights k p i) = ∑ j, p j := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp [extendWeights,j.isLt]

theorem extendWeights_adjacent_sum {k : ℕ} (p : Fin k → ℝ) :
    (∑ i ∈ Finset.range k, (extendWeights k p i + extendWeights k p (i+1))) =
      2 * (∑ j, p j) - extendWeights k p 0 := by
  rw [Finset.sum_add_distrib,extendWeights_sum_range]
  have h := Finset.sum_range_succ' (f := extendWeights k p) k
  rw [Finset.sum_range_succ,extendWeights_sum_range] at h
  have hz : extendWeights k p k = 0 := by simp [extendWeights]
  rw [hz,add_zero] at h
  linarith

theorem scaleEntropyObjective {k : ℕ} (p : Fin k → ℝ) (m : ℝ) :
    familyObjective k (fun j => m*p j) =
      -3*m*(∑ j, Real.negMulLog (p j)) +
        2*m*(∑ i ∈ Finset.range k, Real.negMulLog (extendWeights k p i +
          extendWeights k p (i+1))) +
        m*Real.negMulLog (extendWeights k p 0+extendWeights k p 0) -
        Real.negMulLog 2 + (∑ j,p j)*Real.negMulLog m := by
  unfold familyObjective
  simp_rw [extendWeights_scale, ← mul_add,Real.negMulLog_mul]
  have h₁ : (∑ i ∈ Finset.range k, Real.negMulLog (extendWeights k p i)) =
      ∑ j, Real.negMulLog (p j) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp [extendWeights,j.isLt]
  simp_rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
  rw [extendWeights_sum_range,extendWeights_adjacent_sum p,h₁]
  ring

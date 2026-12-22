import PairHistogram

open scoped BigOperators

theorem neighbor_bound {k : ℕ} (hk : 2 ≤ k) (j : ℕ) (hj : j < k) :
    evenNeighbor j < 2*k ∧ oddNeighbor j < 2*k := by
  unfold evenNeighbor oddNeighbor
  split <;> split <;> try omega
  all_goals split <;> omega

theorem entropyTagAD {k : ℕ} (hk : 2 ≤ k) (p : Fin k → ℝ) :
    entropyOfMap (fun v : Bool × Fin k => p v.2) (fun v => wrapSite (show 0 < k by omega) (shiftD v)) =
      ∑ i ∈ Finset.range (2*k), Real.negMulLog (extendWeights k p i +
        extendWeights k p (evenNeighbor i)) := by
  rw [← entropyOfMap_paired_residue (show 0 < k by omega) p true evenNeighbor evenNeighbor_involutive
    (fun j hj => (neighbor_bound hk j hj).1)]
  apply congrArg (entropyOfMap (fun v : Bool × Fin k => p v.2))
  funext v
  obtain ⟨b,j⟩ := v
  cases b <;> simp [shiftD,familyOffset_evenNeighbor]

theorem entropyTagAC {k : ℕ} (hk : 2 ≤ k) (p : Fin k → ℝ) :
    entropyOfMap (fun v : Bool × Fin k => p v.2) (fun v => wrapSite (show 0 < k by omega) (shiftC v)) =
      ∑ i ∈ Finset.range (2*k), Real.negMulLog (extendWeights k p i +
        extendWeights k p (oddNeighbor i)) := by
  rw [← entropyOfMap_paired_residue (show 0 < k by omega) p false oddNeighbor oddNeighbor_involutive
    (fun j hj => (neighbor_bound hk j hj).2)]
  apply congrArg (entropyOfMap (fun v : Bool × Fin k => p v.2))
  funext v
  obtain ⟨b,j⟩ := v
  cases b <;> simp [shiftC,familyOffset_oddNeighbor]

theorem entropyTagBC {k : ℕ} (hk : 2 ≤ k) (p : Fin k → ℝ) :
    entropyOfMap (fun v : Bool × Fin k => p v.2) (fun v => wrapSite (show 0 < k by omega) (shiftC v-shiftB v)) =
      ∑ i ∈ Finset.range (2*k), Real.negMulLog (extendWeights k p i +
        extendWeights k p (evenNeighbor i)) := by
  rw [← entropyOfMap_paired_residue (show 0 < k by omega) p false evenNeighbor evenNeighbor_involutive
    (fun j hj => (neighbor_bound hk j hj).1)]
  apply congrArg (entropyOfMap (fun v : Bool × Fin k => p v.2))
  funext v
  obtain ⟨b,j⟩ := v
  have h := familyOffset_evenNeighbor j.val
  cases b <;> simp [shiftB,shiftC]
  congr 1
  linarith

theorem entropyTagBD {k : ℕ} (hk : 2 ≤ k) (p : Fin k → ℝ) :
    entropyOfMap (fun v : Bool × Fin k => p v.2) (fun v => wrapSite (show 0 < k by omega) (shiftD v-shiftB v)) =
      ∑ i ∈ Finset.range (2*k), Real.negMulLog (extendWeights k p i +
        extendWeights k p (oddNeighbor i)) := by
  rw [← entropyOfMap_paired_residue (show 0 < k by omega) p true oddNeighbor oddNeighbor_involutive
    (fun j hj => (neighbor_bound hk j hj).2)]
  apply congrArg (entropyOfMap (fun v : Bool × Fin k => p v.2))
  funext v
  obtain ⟨b,j⟩ := v
  cases b <;> simp [shiftB,shiftD,familyOffset_oddNeighbor]

theorem pairedEntropySum {k : ℕ} (hk : 2 ≤ k) (p : Fin k → ℝ) :
    (∑ i ∈ Finset.range (2*k), Real.negMulLog (extendWeights k p i +
        extendWeights k p (evenNeighbor i))) +
    (∑ i ∈ Finset.range (2*k), Real.negMulLog (extendWeights k p i +
        extendWeights k p (oddNeighbor i))) =
      2 * (∑ i ∈ Finset.range k, Real.negMulLog
        (extendWeights k p i + extendWeights k p (i+1))) +
      Real.negMulLog (extendWeights k p 0+extendWeights k p 0) := by
  let w := extendWeights k p
  let J := Real.negMulLog
  let f := fun i : ℕ => J (w i + w (i+1))
  let g := fun i : ℕ => if i=0 then J (w 0+w 0) else f (i-1)
  have hz (i : ℕ) (hi : k ≤ i) : w i = 0 := by simp [w,extendWeights,show ¬i<k by omega]
  have hf (i : ℕ) (hi : k ≤ i) : f i = 0 := by
    simp [f,J,hz i hi,hz (i+1) (by omega)]
  rw [← Finset.sum_add_distrib]
  have hpoint (i : ℕ) :
      J (w i+w (evenNeighbor i)) + J (w i+w (oddNeighbor i)) = f i+g i := by
    by_cases h : i=0
    · simp [h,f,g,evenNeighbor,oddNeighbor]
    · have he : i-1+1=i := by omega
      by_cases hv : i%2=0
      · simp only [evenNeighbor,oddNeighbor,f,g,h,hv,ite_false,ite_true,zero_ne_one,he]
        rw [add_comm (w i) (w (i-1))]
      · have ho : i%2=1 := by omega
        simp only [evenNeighbor,oddNeighbor,f,g,h,ho,ite_false,ite_true,one_ne_zero,he]
        rw [add_comm (w i) (w (i-1)), add_comm]
  change (∑ i ∈ Finset.range (2*k),
    (J (w i+w (evenNeighbor i)) + J (w i+w (oddNeighbor i)))) = _
  simp_rw [hpoint,Finset.sum_add_distrib]
  have hk2 : k ≤ 2*k := by nlinarith
  have hsF : (∑ i ∈ Finset.range (2*k), f i) = ∑ i ∈ Finset.range k, f i := by
    symm
    apply Finset.sum_subset (Finset.range_mono hk2)
    intro i hi hnot
    exact hf i (by simpa only [Finset.mem_range,not_lt] using hnot)
  have hsG : (∑ i ∈ Finset.range (2*k), g i) =
      J (w 0+w 0) + ∑ i ∈ Finset.range k, f i := by
    obtain ⟨m,hm⟩ : ∃ m, 2*k=m+1 := ⟨2*k-1,by omega⟩
    rw [hm,Finset.sum_range_succ' ]
    have he (i : ℕ) : g (i+1) = f i := by simp [g]
    simp_rw [he]
    rw [show g 0 = J (w 0+w 0) by simp [g]]
    have hs : (∑ i ∈ Finset.range m, f i) = ∑ i ∈ Finset.range k, f i := by
      symm
      apply Finset.sum_subset (Finset.range_mono (show k ≤ m by omega))
      intro i hi hnot
      exact hf i (by simpa only [Finset.mem_range,not_lt] using hnot)
    rw [hs,add_comm]
  rw [hsF,hsG]
  change (∑ i ∈ Finset.range k, f i) + (J (w 0+w 0) + ∑ i ∈ Finset.range k, f i) =
    2 * (∑ i ∈ Finset.range k, f i) + J (w 0+w 0)
  ring

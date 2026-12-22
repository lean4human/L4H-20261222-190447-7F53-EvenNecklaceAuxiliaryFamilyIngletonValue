import Target

namespace NecklaceFamily

/-- The entropy contribution after dividing all masses by a common positive factor. -/
theorem negMulLog_div {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    Real.negMulLog (x / t) = Real.negMulLog x / t + (x / t) * Real.log t := by
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  · simp only [Real.negMulLog_def, Real.log_div (ne_of_gt h) (ne_of_gt ht)]
    ring

theorem sum_negMulLog_div {ι : Type} [Fintype ι] (x : ι → ℝ) {t : ℝ}
    (hx : ∀ i, 0 ≤ x i) (ht : 0 < t) :
    (∑ i, Real.negMulLog (x i / t)) =
      (∑ i, Real.negMulLog (x i)) / t + (∑ i, x i) / t * Real.log t := by
  simp only [negMulLog_div (hx _) ht, Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul]

private abbrev Atom (k : ℕ) := Fin (2 * k) × Fin (2 * k) × Fin (2 * k) × Fin (2 * k)
private abbrev aOf {k : ℕ} (w : Atom k) := w.1
private abbrev bOf {k : ℕ} (w : Atom k) := w.2.1
private abbrev cOf {k : ℕ} (w : Atom k) := w.2.2.1
private abbrev dOf {k : ℕ} (w : Atom k) := w.2.2.2

/-- Combine the four types of entropy identities needed for the family objective. -/
theorem objective_of_entropy_sums {k : ℕ} (hk : 2 ≤ k) (p : Atom k → ℝ) (x : Fin k → ℝ)
    (hABsingle : entropyOfMap p aOf + entropyOfMap p bOf =
      2 * Real.log ((2 * k : ℕ) : ℝ))
    (hAB : entropyOfMap p (fun w => (aOf w, bOf w)) = Real.log (2 * ((2 * k : ℕ) : ℝ)))
    (hMixed : entropyOfMap p (fun w => (aOf w, cOf w)) +
      entropyOfMap p (fun w => (bOf w, cOf w)) +
      entropyOfMap p (fun w => (aOf w, dOf w)) +
      entropyOfMap p (fun w => (bOf w, dOf w)) =
      4 * Real.log (2 * ((2 * k : ℕ) : ℝ)) +
      2 * ∑ i ∈ Finset.range k, Real.negMulLog (extendWeights k x i + extendWeights k x (i + 1)) +
      Real.negMulLog (extendWeights k x 0 + extendWeights k x 0))
    (hFine : entropyOfMap p (fun w => (aOf w, bOf w, cOf w)) +
      entropyOfMap p (fun w => (aOf w, bOf w, dOf w)) +
      entropyOfMap p (fun w => (cOf w, dOf w)) =
      3 * (Real.log (2 * ((2 * k : ℕ) : ℝ)) +
        ∑ i ∈ Finset.range k, Real.negMulLog (extendWeights k x i))) :
    ingletonValue p = familyObjective k x := by
  have hExpand : ingletonValue p =
      -(entropyOfMap p aOf + entropyOfMap p bOf) +
      entropyOfMap p (fun w => (aOf w, bOf w)) +
      (entropyOfMap p (fun w => (aOf w, cOf w)) +
        entropyOfMap p (fun w => (bOf w, cOf w)) +
        entropyOfMap p (fun w => (aOf w, dOf w)) +
        entropyOfMap p (fun w => (bOf w, dOf w))) -
      (entropyOfMap p (fun w => (aOf w, bOf w, cOf w)) +
        entropyOfMap p (fun w => (aOf w, bOf w, dOf w)) +
        entropyOfMap p (fun w => (cOf w, dOf w))) := by
    unfold ingletonValue mutualInfoOf condMutualInfoOf aOf bOf cOf dOf
    ring
  have hn : (2 * k : ℕ) ≠ 0 := by omega
  have hLog := Real.log_mul (x := 2) (y := ((2 * k : ℕ) : ℝ))
    (by norm_num) (by exact_mod_cast hn)
  rw [hExpand, hABsingle, hAB, hMixed, hFine, hLog]
  unfold familyObjective
  rw [Real.negMulLog_def]
  ring

end NecklaceFamily

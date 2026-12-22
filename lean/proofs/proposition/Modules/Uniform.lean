import Projections

open scoped BigOperators

theorem choiceMassSum {k : ℕ} (p : Fin k → ℝ) :
    (∑ v : Bool × Fin k, p v.2) = 2 * ∑ j, p j := by
  rw [Fintype.sum_prod_type]
  simp [nsmul_eq_mul]

theorem entropyA {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) :
    entropyOfMap (familyLaw k p) (fun ω : NecklaceAtom k => ω.1) =
      (2*k : ℕ) * Real.negMulLog (2 * ∑ j, p j) := by
  rw [choiceEntropy hk p]
  change entropyOfMap (fun v : NecklaceChoice k => p v.2.2)
    (fun v => (necklaceAtom hk v).1) = _
  rw [← choiceMassSum p]
  simpa only [necklaceAtom_fst,necklaceShift_zero] using
    entropyOfMap_shift hk (fun v : Bool × Fin k => p v.2) (fun _ => 0)

theorem entropyB {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) :
    entropyOfMap (familyLaw k p) (fun ω : NecklaceAtom k => ω.2.1) =
      (2*k : ℕ) * Real.negMulLog (2 * ∑ j, p j) := by
  rw [choiceEntropy hk p]
  change entropyOfMap (fun v : NecklaceChoice k => p v.2.2)
    (fun v => (necklaceAtom hk v).2.1) = _
  rw [← choiceMassSum p]
  simpa only [necklaceAtom_shifts'] using
    entropyOfMap_shift hk (fun v : Bool × Fin k => p v.2) shiftB

theorem entropyC {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) :
    entropyOfMap (familyLaw k p) (fun ω : NecklaceAtom k => ω.2.2.1) =
      (2*k : ℕ) * Real.negMulLog (2 * ∑ j, p j) := by
  rw [choiceEntropy hk p]
  change entropyOfMap (fun v : NecklaceChoice k => p v.2.2)
    (fun v => (necklaceAtom hk v).2.2.1) = _
  rw [← choiceMassSum p]
  simpa only [necklaceAtom_shifts'] using
    entropyOfMap_shift hk (fun v : Bool × Fin k => p v.2) shiftC

theorem entropyD {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) :
    entropyOfMap (familyLaw k p) (fun ω : NecklaceAtom k => ω.2.2.2) =
      (2*k : ℕ) * Real.negMulLog (2 * ∑ j, p j) := by
  rw [choiceEntropy hk p]
  change entropyOfMap (fun v : NecklaceChoice k => p v.2.2)
    (fun v => (necklaceAtom hk v).2.2.2) = _
  rw [← choiceMassSum p]
  simpa only [necklaceAtom_shifts'] using
    entropyOfMap_shift hk (fun v : Bool × Fin k => p v.2) shiftD

theorem entropyAB {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) :
    entropyOfMap (familyLaw k p) (fun ω : NecklaceAtom k => (ω.1,ω.2.1)) =
      2 * (2*k : ℕ) * Real.negMulLog (∑ j, p j) := by
  rw [choiceEntropy hk p]
  change entropyOfMap (fun v : NecklaceChoice k => p v.2.2)
    (fun v => ((necklaceAtom hk v).1,(necklaceAtom hk v).2.1)) = _
  simp only [necklaceAtom_shifts']
  have hEq (a : NecklaceSite k) (v : Bool × Fin k) :
      necklaceShift hk 0 a = a := necklaceShift_zero hk a
  have h := entropyOfMap_two_shifts hk (fun v : Bool × Fin k => p v.2) (fun _ => 0) shiftB
  simp only [necklaceShift_zero,sub_zero] at h
  rw [h]
  have hTag : entropyOfMap (fun v : Bool × Fin k => p v.2)
      (fun v => wrapSite hk (shiftB v)) =
        2 * Real.negMulLog (∑ j, p j) := by
    unfold entropyOfMap
    have hne : wrapSite hk 0 ≠ wrapSite hk 1 := by
      intro he
      have hc := congrArg (fun z : NecklaceSite k => (z.val : ℤ)) he
      simp only [wrapSite_val] at hc
      have hN : (1 : ℤ) < ((2*k : ℕ) : ℤ) := by exact_mod_cast (show 1 < 2*k by omega)
      rw [Int.zero_emod,Int.emod_eq_of_lt (by norm_num) hN] at hc
      omega
    let x := wrapSite hk 0
    let y := wrapSite hk 1
    have hmass (a : NecklaceSite k) :
        (∑ v ∈ Finset.univ.filter (fun v : Bool × Fin k => wrapSite hk (shiftB v) = a), p v.2) =
          if a=x ∨ a=y then ∑ j, p j else 0 := by
      rw [Finset.sum_filter,Fintype.sum_prod_type]
      have hb : (Finset.univ : Finset Bool) = {false,true} := by decide
      rw [hb,Finset.sum_pair (by decide)]
      by_cases hx : a=x
      · subst a
        simp [shiftB,x,y,hne,hne.symm]
      · by_cases hy : a=y
        · subst a
          simp [shiftB,x,y,hne,hne.symm]
        · have hx' : x ≠ a := Ne.symm hx
          have hy' : y ≠ a := Ne.symm hy
          simp [shiftB,x,y,hx,hy,hx',hy']
    simp_rw [hmass]
    have hh (a : NecklaceSite k) :
        Real.negMulLog (if a=x ∨ a=y then ∑ j, p j else 0) =
          if a=x ∨ a=y then Real.negMulLog (∑ j, p j) else 0 := by
      split <;> simp [Real.negMulLog_zero]
    simp_rw [hh]
    rw [← Finset.sum_filter]
    have hf : (Finset.univ.filter (fun a : NecklaceSite k => a=x ∨ a=y)) = {x,y} := by
      ext a
      simp
    rw [hf,Finset.sum_pair hne]
    ring
  rw [hTag]
  push_cast
  ring

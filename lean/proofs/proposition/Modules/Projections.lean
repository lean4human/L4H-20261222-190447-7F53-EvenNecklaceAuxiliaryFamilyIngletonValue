import Entropy

open scoped BigOperators

def shiftB {k : ℕ} (v : Bool × Fin k) : ℤ := if v.1 then 1 else 0

def shiftC {k : ℕ} (v : Bool × Fin k) : ℤ :=
  if v.1 then -familyOffset v.2 else familyOffset v.2

def shiftD {k : ℕ} (v : Bool × Fin k) : ℤ :=
  if v.1 then 1 + familyOffset v.2 else -familyOffset v.2

theorem necklaceShift_zero {k : ℕ} (hk : 0 < k) (a : NecklaceSite k) :
    necklaceShift hk 0 a = a := by
  change wrapSite hk ((a.val : ℤ)+0) = a
  rw [add_zero,wrapSite_of_val]

theorem necklaceAtom_shifts {k : ℕ} (hk : 0 < k) (a : NecklaceSite k) (v : Bool × Fin k) :
    necklaceAtom hk (a,v) =
      (a,necklaceShift hk (shiftB v) a,necklaceShift hk (shiftC v) a,
        necklaceShift hk (shiftD v) a) := by
  obtain ⟨b,j⟩ := v
  cases b
  · simp [necklaceAtom,shiftB,shiftC,shiftD,necklaceShift,sub_eq_add_neg]
    rw [wrapSite_of_val]
  · simp only [necklaceAtom,shiftB,shiftC,shiftD,ite_true,nextSite_eq_shift]
    change (_,_,wrapSite hk ((a.val : ℤ)-familyOffset j),
      wrapSite hk (((wrapSite hk ((a.val : ℤ)+1)).val : ℤ)+familyOffset j)) = _
    rw [wrapSite_add,add_assoc,sub_eq_add_neg]
    rfl

theorem necklaceAtom_shifts' {k : ℕ} (hk : 0 < k) (v : NecklaceChoice k) :
    necklaceAtom hk v =
      (v.1,necklaceShift hk (shiftB v.2) v.1,necklaceShift hk (shiftC v.2) v.1,
        necklaceShift hk (shiftD v.2) v.1) := necklaceAtom_shifts hk v.1 v.2

theorem entropyOfMap_two_shifts {k : ℕ} {I : Type} [Fintype I] (hk : 0 < k)
    (p : I → ℝ) (s t : I → ℤ) :
    entropyOfMap (fun v : NecklaceSite k × I => p v.2)
      (fun v => (necklaceShift hk (s v.2) v.1,necklaceShift hk (t v.2) v.1)) =
      (2*k : ℕ) * entropyOfMap p (fun i => wrapSite hk (t i-s i)) := by
  rw [← entropyOfMap_congr_equiv _ _ (necklaceDifference hk)]
  calc
    _ = entropyOfMap (fun v : NecklaceSite k × I => p v.2)
        (fun v => (necklaceShift hk (s v.2) v.1,wrapSite hk (t v.2-s v.2))) := by
          apply congrArg (entropyOfMap (fun v : NecklaceSite k × I => p v.2))
          funext v
          exact necklaceDifference_shift hk _ _ _
    _ = _ := entropyOfMap_shift_tag hk p s (fun i => wrapSite hk (t i-s i))

theorem entropyAD {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) :
    entropyOfMap (familyLaw k p) (fun ω : NecklaceAtom k => (ω.1,ω.2.2.2)) =
      (2*k : ℕ) * entropyOfMap (fun v : Bool × Fin k => p v.2)
        (fun v => wrapSite hk (shiftD v)) := by
  rw [choiceEntropy hk p]
  change entropyOfMap (fun v : NecklaceChoice k => p v.2.2)
    (fun v => ((necklaceAtom hk v).1,(necklaceAtom hk v).2.2.2)) = _
  simpa only [sub_zero,necklaceShift_zero,necklaceAtom_shifts']
    using entropyOfMap_two_shifts hk (fun v : Bool × Fin k => p v.2)
      (fun _ => 0) shiftD

theorem entropyAC {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) :
    entropyOfMap (familyLaw k p) (fun ω : NecklaceAtom k => (ω.1,ω.2.2.1)) =
      (2*k : ℕ) * entropyOfMap (fun v : Bool × Fin k => p v.2)
        (fun v => wrapSite hk (shiftC v)) := by
  rw [choiceEntropy hk p]
  change entropyOfMap (fun v : NecklaceChoice k => p v.2.2)
    (fun v => ((necklaceAtom hk v).1,(necklaceAtom hk v).2.2.1)) = _
  simpa only [sub_zero,necklaceShift_zero,necklaceAtom_shifts']
    using entropyOfMap_two_shifts hk (fun v : Bool × Fin k => p v.2)
      (fun _ => 0) shiftC

theorem entropyBC {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) :
    entropyOfMap (familyLaw k p) (fun ω : NecklaceAtom k => (ω.2.1,ω.2.2.1)) =
      (2*k : ℕ) * entropyOfMap (fun v : Bool × Fin k => p v.2)
        (fun v => wrapSite hk (shiftC v - shiftB v)) := by
  have h := entropyOfMap_two_shifts hk (fun v : Bool × Fin k => p v.2) shiftB shiftC
  rw [choiceEntropy hk p]
  change entropyOfMap (fun v : NecklaceChoice k => p v.2.2)
    (fun v => ((necklaceAtom hk v).2.1,(necklaceAtom hk v).2.2.1)) = _
  simpa only [necklaceAtom_shifts'] using h

theorem entropyBD {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) :
    entropyOfMap (familyLaw k p) (fun ω : NecklaceAtom k => (ω.2.1,ω.2.2.2)) =
      (2*k : ℕ) * entropyOfMap (fun v : Bool × Fin k => p v.2)
        (fun v => wrapSite hk (shiftD v - shiftB v)) := by
  have h := entropyOfMap_two_shifts hk (fun v : Bool × Fin k => p v.2) shiftB shiftD
  rw [choiceEntropy hk p]
  change entropyOfMap (fun v : NecklaceChoice k => p v.2.2)
    (fun v => ((necklaceAtom hk v).2.1,(necklaceAtom hk v).2.2.2)) = _
  simpa only [necklaceAtom_shifts'] using h

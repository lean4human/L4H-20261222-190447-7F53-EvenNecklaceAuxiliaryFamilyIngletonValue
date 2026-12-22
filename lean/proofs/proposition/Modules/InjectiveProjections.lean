import Projections
import PairHistogram

open scoped BigOperators

theorem cdTag_injective {k : ℕ} (hk : 0 < k) :
    Function.Injective (fun v : Bool × Fin k => wrapSite hk (shiftD v-shiftC v)) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  have hBound (l : Fin k) : -(k : ℤ) ≤ 2 * familyOffset l ∧ 2 * familyOffset l < k := by
    unfold familyOffset
    split <;> have := l.isLt <;> omega
  have hi := hBound i
  have hj := hBound j
  cases b <;> cases c
  · simp [shiftD,shiftC] at h
    have he := wrapSite_inj_of_distance hk (by omega) (by omega) h
    have hf : familyOffset i = familyOffset j := by omega
    exact congrArg (Prod.mk false) (Fin.ext (familyOffset_inj hf))
  · have hh := congrArg (fun a : NecklaceSite k => (a.val : ℤ)) h
    simp only [wrapSite_val,shiftD,shiftC,Bool.false_eq_true,ite_true,ite_false] at hh
    push_cast at hh
    have hz := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hh
    obtain ⟨q,hq⟩ := Int.dvd_of_emod_eq_zero hz
    have ht : (2*(k : ℤ))*q=2*((k : ℤ)*q) := by ring
    omega
  · have hh := congrArg (fun a : NecklaceSite k => (a.val : ℤ)) h
    simp only [wrapSite_val,shiftD,shiftC,Bool.false_eq_true,ite_true,ite_false] at hh
    push_cast at hh
    have hz := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hh
    obtain ⟨q,hq⟩ := Int.dvd_of_emod_eq_zero hz
    have ht : (2*(k : ℤ))*q=2*((k : ℤ)*q) := by ring
    omega
  · simp [shiftD,shiftC] at h
    have he := wrapSite_inj_of_distance hk (by omega) (by omega) h
    have hf : familyOffset i = familyOffset j := by omega
    exact congrArg (Prod.mk true) (Fin.ext (familyOffset_inj hf))

theorem choiceLogSum {k : ℕ} (p : Fin k → ℝ) :
    (∑ v : Bool × Fin k, Real.negMulLog (p v.2)) =
      2 * ∑ j, Real.negMulLog (p j) := by
  rw [Fintype.sum_prod_type]
  simp [nsmul_eq_mul]

theorem entropyCD {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) :
    entropyOfMap (familyLaw k p) (fun ω : NecklaceAtom k => (ω.2.2.1,ω.2.2.2)) =
      (2*k : ℕ) * (2 * ∑ j, Real.negMulLog (p j)) := by
  rw [choiceEntropy hk p]
  change entropyOfMap (fun v : NecklaceChoice k => p v.2.2)
    (fun v => ((necklaceAtom hk v).2.2.1,(necklaceAtom hk v).2.2.2)) = _
  simp only [necklaceAtom_shifts']
  rw [entropyOfMap_two_shifts hk (fun v : Bool × Fin k => p v.2) shiftC shiftD]
  rw [entropyOfMap_injective _ _ (cdTag_injective hk),choiceLogSum]

theorem tripleABC_injective {k : ℕ} (hk : 0 < k) :
    Function.Injective (fun v : NecklaceChoice k =>
      ((necklaceAtom hk v).1,(necklaceAtom hk v).2.1,(necklaceAtom hk v).2.2.1)) := by
  rintro ⟨a,b,i⟩ ⟨x,c,j⟩ h
  simp only [necklaceAtom_fst,necklaceAtom_snd,Prod.mk.injEq] at h
  obtain ⟨rfl,hb,hc⟩ := h
  have hb' : b=c := by
    cases b <;> cases c
    · rfl
    · exact False.elim (nextSite_ne hk a hb.symm)
    · exact False.elim (nextSite_ne hk a hb)
    · rfl
  subst c
  cases b
  · change wrapSite hk ((a.val : ℤ)+familyOffset i) =
      wrapSite hk ((a.val : ℤ)+familyOffset j) at hc
    have he := wrapSite_offset_inj hk _ _ _ hc
    subst j
    rfl
  · change wrapSite hk ((a.val : ℤ)-familyOffset i) =
      wrapSite hk ((a.val : ℤ)-familyOffset j) at hc
    have hd := familyOffset_diff i j
    have he := wrapSite_inj_of_distance hk (by omega) (by omega) hc
    have hf : i=j := Fin.ext (familyOffset_inj (by omega))
    subst j
    rfl

theorem tripleABD_injective {k : ℕ} (hk : 0 < k) :
    Function.Injective (fun v : NecklaceChoice k =>
      ((necklaceAtom hk v).1,(necklaceAtom hk v).2.1,(necklaceAtom hk v).2.2.2)) := by
  rintro ⟨a,b,i⟩ ⟨x,c,j⟩ h
  simp only [necklaceAtom_fst,necklaceAtom_snd,Prod.mk.injEq] at h
  obtain ⟨rfl,hb,hc⟩ := h
  have hb' : b=c := by
    cases b <;> cases c
    · rfl
    · exact False.elim (nextSite_ne hk a hb.symm)
    · exact False.elim (nextSite_ne hk a hb)
    · rfl
  subst c
  cases b
  · change wrapSite hk ((a.val : ℤ)-familyOffset i) =
      wrapSite hk ((a.val : ℤ)-familyOffset j) at hc
    have hd := familyOffset_diff i j
    have he := wrapSite_inj_of_distance hk (by omega) (by omega) hc
    have hf : i=j := Fin.ext (familyOffset_inj (by omega))
    subst j
    rfl
  · change wrapSite hk (((nextSite hk a).val : ℤ)+familyOffset i) =
      wrapSite hk (((nextSite hk a).val : ℤ)+familyOffset j) at hc
    have he := wrapSite_offset_inj hk _ _ _ hc
    subst j
    rfl

theorem entropyABC {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) :
    entropyOfMap (familyLaw k p) (fun ω : NecklaceAtom k => (ω.1,ω.2.1,ω.2.2.1)) =
      (2*k : ℕ) * (2 * ∑ j, Real.negMulLog (p j)) := by
  rw [choiceEntropy hk p]
  change entropyOfMap (fun v : NecklaceChoice k => p v.2.2)
    (fun v => ((necklaceAtom hk v).1,(necklaceAtom hk v).2.1,(necklaceAtom hk v).2.2.1)) = _
  rw [entropyOfMap_injective _ _ (tripleABC_injective hk), Fintype.sum_prod_type]
  simp [choiceLogSum,nsmul_eq_mul]

theorem entropyABD {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) :
    entropyOfMap (familyLaw k p) (fun ω : NecklaceAtom k => (ω.1,ω.2.1,ω.2.2.2)) =
      (2*k : ℕ) * (2 * ∑ j, Real.negMulLog (p j)) := by
  rw [choiceEntropy hk p]
  change entropyOfMap (fun v : NecklaceChoice k => p v.2.2)
    (fun v => ((necklaceAtom hk v).1,(necklaceAtom hk v).2.1,(necklaceAtom hk v).2.2.2)) = _
  rw [entropyOfMap_injective _ _ (tripleABD_injective hk), Fintype.sum_prod_type]
  simp [choiceLogSum,nsmul_eq_mul]

import Projections

open scoped BigOperators

/-- Pair even indices with their successors. -/
def evenNeighbor (i : ℕ) : ℕ := if i % 2 = 0 then i+1 else i-1

/-- Pair odd indices with their successors, leaving the first index fixed. -/
def oddNeighbor (i : ℕ) : ℕ := if i = 0 then 0 else if i % 2 = 1 then i+1 else i-1

theorem evenNeighbor_involutive : Function.Involutive evenNeighbor := by
  intro i
  unfold evenNeighbor
  split <;> split <;> omega

theorem oddNeighbor_involutive : Function.Involutive oddNeighbor := by
  intro i
  by_cases h0 : i = 0
  · subst i
    rfl
  · by_cases h : i % 2 = 1
    · have hp : (i+1)%2 ≠ 1 := by omega
      simp [oddNeighbor,h0,h,hp]
    · have hn : i-1 ≠ 0 := by omega
      have hp : (i-1)%2 = 1 := by omega
      simp [oddNeighbor,h0,h,hn,hp]
      omega

theorem familyOffset_evenNeighbor (i : ℕ) :
    -familyOffset (evenNeighbor i) = 1 + familyOffset i := by
  unfold evenNeighbor familyOffset
  split <;> split <;> omega

theorem familyOffset_oddNeighbor (i : ℕ) :
    familyOffset (oddNeighbor i) = -familyOffset i := by
  unfold oddNeighbor familyOffset
  split
  · simp_all
  · split <;> split <;> split <;> omega

/-- A short interval of integer offsets has no repeated residues. -/
theorem wrapSite_inj_of_distance {k : ℕ} (hk : 0 < k) {x y : ℤ}
    (hl : -(2 * (k : ℤ)) < x-y) (hr : x-y < 2 * (k : ℤ))
    (h : wrapSite hk x = wrapSite hk y) : x = y := by
  have hc := congrArg (fun z : NecklaceSite k => (z.val : ℤ)) h
  simp only [wrapSite_val] at hc
  push_cast at hc
  have hz := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hc
  by_contra hn
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hn) with hd | hd
  · have he := Int.emod_eq_of_lt (a := x-y+2*(k : ℤ)) (b := 2*(k : ℤ)) (by omega) (by omega)
    rw [Int.add_emod_right] at he
    omega
  · rw [Int.emod_eq_of_lt (by omega) hr] at hz
    omega

theorem offsetResidue_injective {k : ℕ} (hk : 0 < k) (s : Bool) :
    Function.Injective (fun i : Fin (2*k) =>
      wrapSite hk (if s then -familyOffset i else familyOffset i)) := by
  intro i j h
  have hd := familyOffset_diff i j
  push_cast at hd
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
  · exact Fin.ext (familyOffset_inj (wrapSite_inj_of_distance hk (by omega) (by omega) h))
  · have he := wrapSite_inj_of_distance hk (by omega) (by omega) h
    exact Fin.ext (familyOffset_inj (neg_injective he))

noncomputable def offsetResidueEquiv {k : ℕ} (hk : 0 < k) (s : Bool) :
    Equiv.Perm (Fin (2*k)) :=
  Equiv.ofBijective _ ⟨offsetResidue_injective hk s,
    Finite.injective_iff_surjective.mp (offsetResidue_injective hk s)⟩

theorem extendWeights_sum {k : ℕ} (p : Fin k → ℝ) (i : ℕ) :
    (∑ j : Fin k, if j.val = i then p j else 0) = extendWeights k p i := by
  classical
  unfold extendWeights
  split
  next hi =>
    have he (j : Fin k) : j.val = i ↔ j = ⟨i,hi⟩ := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp_rw [he]
    simp
  next hi =>
    apply Finset.sum_eq_zero
    intro j _
    split
    next h => exact False.elim (hi (h ▸ j.isLt))
    next => rfl

theorem entropyOfMap_paired_residue {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ)
    (negative : Bool) (neighbor : ℕ → ℕ) (hInv : Function.Involutive neighbor)
    (hBelow : ∀ j < k, neighbor j < 2*k) :
    entropyOfMap (fun v : Bool × Fin k => p v.2)
      (fun v => wrapSite hk (let i := if v.1 then neighbor v.2 else v.2.val
        if negative then -familyOffset i else familyOffset i)) =
      ∑ i ∈ Finset.range (2*k),
        Real.negMulLog (extendWeights k p i + extendWeights k p (neighbor i)) := by
  classical
  unfold entropyOfMap
  let e := offsetResidueEquiv hk negative
  rw [← Equiv.sum_comp e]
  simp only [Finset.sum_filter]
  have hf (i : Fin (2*k)) :
      (∑ v : Bool × Fin k, if wrapSite hk (let j := if v.1 then neighbor v.2 else v.2.val
          if negative then -familyOffset j else familyOffset j) = e i then p v.2 else 0) =
        extendWeights k p i + extendWeights k p (neighbor i) := by
    rw [Fintype.sum_prod_type]
    have hb : (Finset.univ : Finset Bool) = {false,true} := by decide
    rw [hb,Finset.sum_pair (by decide)]
    have hfalse (j : Fin k) :
        (wrapSite hk (if negative then -familyOffset j else familyOffset j) = e i) ↔
          j.val = i.val := by
      let j' : Fin (2*k) := ⟨j.val,by have := j.isLt; omega⟩
      change e j' = e i ↔ _
      exact e.injective.eq_iff.trans Fin.val_inj.symm
    have htrue (j : Fin k) :
        (wrapSite hk (if negative then -familyOffset (neighbor j) else familyOffset (neighbor j)) =
          e i) ↔ j.val = neighbor i.val := by
      let j' : Fin (2*k) := ⟨neighbor j,hBelow j j.isLt⟩
      change e j' = e i ↔ _
      rw [e.injective.eq_iff,← Fin.val_inj]
      change neighbor j.val = i.val ↔ _
      constructor
      · intro h
        rw [← h, hInv j.val]
      · intro h
        rw [h, hInv i.val]
    simp only [Bool.false_eq_true,ite_false,ite_true,hfalse,htrue]
    rw [extendWeights_sum,extendWeights_sum]
  simp_rw [hf]
  exact Fin.sum_univ_eq_sum_range
    (fun i => Real.negMulLog (extendWeights k p i + extendWeights k p (neighbor i))) (2*k)

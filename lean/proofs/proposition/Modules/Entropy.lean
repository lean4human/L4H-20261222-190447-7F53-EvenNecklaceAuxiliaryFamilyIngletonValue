import Marginals

open scoped BigOperators

theorem entropyOfMap_push {Ω X Y : Type} [Fintype Ω] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (q : Ω → ℝ) (g : Ω → X) (f : X → Y) :
    entropyOfMap (fun x => ∑ v, if g v = x then q v else 0) f =
      entropyOfMap q (f ∘ g) := by
  unfold entropyOfMap
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  simp only [Finset.sum_filter]
  have h (x : X) :
      (if f x = y then ∑ v, if g v = x then q v else 0 else 0) =
      ∑ v, if g v = x then (if f x = y then q v else 0) else 0 := by
    by_cases hxy : f x = y
    · simp only [hxy, ite_true]
    · simp only [hxy, ite_false]
      simp
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp

theorem entropyOfMap_congr_equiv {Ω X Y : Type} [Fintype Ω] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (q : Ω → ℝ) (g : Ω → X) (e : X ≃ Y) :
    entropyOfMap q (e ∘ g) = entropyOfMap q g := by
  unfold entropyOfMap
  symm
  apply Fintype.sum_equiv e
  intro x
  simp [e.injective.eq_iff]

theorem entropyOfMap_injective {Ω X : Type} [Fintype Ω] [Fintype X]
    [DecidableEq X] (q : Ω → ℝ) (g : Ω → X) (hg : Function.Injective g) :
    entropyOfMap q g = ∑ v, Real.negMulLog (q v) := by
  classical
  unfold entropyOfMap
  rw [← Finset.sum_filter_add_sum_filter_not (p := fun x => x ∈ Set.range g)]
  have hn : (∑ x ∈ Finset.univ.filter (fun x => x ∉ Set.range g),
      Real.negMulLog (∑ v ∈ Finset.univ.filter (fun v => g v = x), q v)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have he : ∀ v, g v ≠ x := fun v hv => (Finset.mem_filter.mp hx).2 ⟨v,hv⟩
    simp [he]
  rw [hn, add_zero]
  symm
  apply Finset.sum_bij (fun v _ => g v)
  · intro v _
    simp
  · exact fun _ _ _ _ h => hg h
  · intro x hx
    obtain ⟨v,rfl⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨v,Finset.mem_univ _,rfl⟩
  · intro v _
    rw [Finset.sum_filter]
    simp [hg.eq_iff]

theorem wrapSite_add {k : ℕ} (hk : 0 < k) (x t : ℤ) :
    wrapSite hk (((wrapSite hk x).val : ℤ) + t) = wrapSite hk (x+t) := by
  apply Fin.ext
  exact_mod_cast (show ((wrapSite hk (((wrapSite hk x).val : ℤ) + t)).val : ℤ) =
    ((wrapSite hk (x+t)).val : ℤ) by
      simp only [wrapSite_val]
      exact Int.emod_add_emod _ _ _)

theorem wrapSite_of_val {k : ℕ} (hk : 0 < k) (a : NecklaceSite k) :
    wrapSite hk a.val = a := by
  apply Fin.ext
  have hv := wrapSite_val hk (a.val : ℤ)
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast a.isLt)] at hv
  exact_mod_cast hv

def necklaceShift {k : ℕ} (hk : 0 < k) (t : ℤ) : Equiv.Perm (NecklaceSite k) where
  toFun a := wrapSite hk ((a.val : ℤ)+t)
  invFun a := wrapSite hk ((a.val : ℤ)+(-t))
  left_inv a := by
    change wrapSite hk (((wrapSite hk ((a.val : ℤ)+t)).val : ℤ) + (-t)) = a
    rw [wrapSite_add, add_neg_cancel_right, wrapSite_of_val]
  right_inv a := by
    change wrapSite hk (((wrapSite hk ((a.val : ℤ)+(-t))).val : ℤ) + t) = a
    rw [wrapSite_add, neg_add_cancel_right, wrapSite_of_val]

theorem nextSite_eq_shift {k : ℕ} (hk : 0 < k) (a : NecklaceSite k) :
    nextSite hk a = necklaceShift hk 1 a := by
  apply Fin.ext
  have hv := wrapSite_val hk ((a.val : ℤ)+1)
  change (a.val+1)%(2*k) = (wrapSite hk ((a.val : ℤ)+1)).val
  exact_mod_cast hv.symm

def necklaceDifference {k : ℕ} (hk : 0 < k) : Equiv.Perm (NecklaceSite k × NecklaceSite k) where
  toFun v := (v.1,wrapSite hk ((v.2.val : ℤ)-(v.1.val : ℤ)))
  invFun v := (v.1,wrapSite hk ((v.2.val : ℤ)+(v.1.val : ℤ)))
  left_inv := by
    rintro ⟨x,y⟩
    change (x,wrapSite hk (((wrapSite hk ((y.val : ℤ)-(x.val : ℤ))).val : ℤ)+(x.val : ℤ))) = (x,y)
    rw [wrapSite_add, sub_add_cancel, wrapSite_of_val]
  right_inv := by
    rintro ⟨x,y⟩
    change (x,wrapSite hk (((wrapSite hk ((y.val : ℤ)+(x.val : ℤ))).val : ℤ)-(x.val : ℤ))) = (x,y)
    rw [sub_eq_add_neg,wrapSite_add,add_neg_cancel_right,wrapSite_of_val]

theorem necklaceDifference_shift {k : ℕ} (hk : 0 < k) (s t : ℤ) (a : NecklaceSite k) :
    necklaceDifference hk (necklaceShift hk s a, necklaceShift hk t a) =
      (necklaceShift hk s a, wrapSite hk (t-s)) := by
  apply Prod.ext
  · rfl
  · apply Fin.ext
    have hv : ((wrapSite hk (((necklaceShift hk t a).val : ℤ) -
        ((necklaceShift hk s a).val : ℤ))).val : ℤ) = (wrapSite hk (t-s)).val := by
      change ((wrapSite hk (((wrapSite hk ((a.val : ℤ)+t)).val : ℤ) -
        ((wrapSite hk ((a.val : ℤ)+s)).val : ℤ))).val : ℤ) = (wrapSite hk (t-s)).val
      simp only [wrapSite_val]
      rw [← Int.sub_emod]
      ring_nf
    change (wrapSite hk (((necklaceShift hk t a).val : ℤ) -
      ((necklaceShift hk s a).val : ℤ))).val = (wrapSite hk (t-s)).val
    exact_mod_cast hv

theorem choiceEntropy {k : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]
    (hk : 0 < k) (p : Fin k → ℝ) (f : NecklaceAtom k → Y) :
    entropyOfMap (familyLaw k p) f =
      entropyOfMap (fun v : NecklaceChoice k => p v.2.2) (f ∘ necklaceAtom hk) := by
  have h : familyLaw k p = fun x =>
      ∑ v : NecklaceChoice k, if necklaceAtom hk v = x then p v.2.2 else 0 :=
    funext (familyLaw_push hk p)
  rw [h]
  exact entropyOfMap_push _ _ _

theorem entropyOfMap_shift_tag {k : ℕ} {I T : Type} [Fintype I] [Fintype T]
    [DecidableEq T] (hk : 0 < k) (p : I → ℝ) (s : I → ℤ) (tag : I → T) :
    entropyOfMap (fun v : NecklaceSite k × I => p v.2)
      (fun v => (necklaceShift hk (s v.2) v.1, tag v.2)) =
        (2*k : ℕ) * entropyOfMap p tag := by
  classical
  unfold entropyOfMap
  rw [Fintype.sum_prod_type]
  have h (a : NecklaceSite k) (z : T) :
      (∑ v : NecklaceSite k × I, if (necklaceShift hk (s v.2) v.1, tag v.2) = (a,z)
        then p v.2 else 0) = ∑ i : I, if tag i = z then p i else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Prod.mk.injEq]
    by_cases hi : tag i = z
    · simp only [hi, and_true]
      exact (Equiv.sum_comp (necklaceShift hk (s i)) (fun b => if b = a then p i else 0)).trans (by simp)
    · simp [hi]
  simp only [Finset.sum_filter]
  simp_rw [h]
  simp [nsmul_eq_mul]

theorem entropyOfMap_shift {k : ℕ} {I : Type} [Fintype I]
    (hk : 0 < k) (p : I → ℝ) (s : I → ℤ) :
    entropyOfMap (fun v : NecklaceSite k × I => p v.2)
      (fun v => necklaceShift hk (s v.2) v.1) =
        (2*k : ℕ) * Real.negMulLog (∑ i, p i) := by
  let e : NecklaceSite k ≃ NecklaceSite k × Unit :=
    ⟨fun a => (a,()),Prod.fst,fun _ => rfl,fun ⟨_,()⟩ => rfl⟩
  rw [← entropyOfMap_congr_equiv _ _ e]
  calc
    _ = (2*k : ℕ) * entropyOfMap p (fun _ : I => ()) :=
      entropyOfMap_shift_tag hk p s (fun _ : I => ())
    _ = _ := by simp [entropyOfMap]

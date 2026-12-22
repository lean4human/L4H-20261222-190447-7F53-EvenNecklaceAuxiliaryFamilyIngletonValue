import Target
import Pushforward

theorem necklaceAtom_fst {k : ℕ} (hk : 0 < k) (v : NecklaceChoice k) :
    (necklaceAtom hk v).1 = v.1 := by
  obtain ⟨i,b,j⟩ := v
  cases b <;> rfl

theorem necklaceAtom_snd {k : ℕ} (hk : 0 < k) (v : NecklaceChoice k) :
    (necklaceAtom hk v).2.1 = if v.2.1 then nextSite hk v.1 else v.1 := by
  obtain ⟨i,b,j⟩ := v
  cases b <;> rfl

theorem familyLaw_nonneg {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) (hp : ∀ j, 0 ≤ p j)
    (ω : NecklaceAtom k) : 0 ≤ familyLaw k p ω := by
  rw [familyLaw_push hk]
  apply Finset.sum_nonneg
  intro v _
  split
  · exact hp _
  · rfl

theorem sum_necklaceAtom_ab {k : ℕ} (hk : 0 < k) (a b : NecklaceSite k)
    (v : NecklaceChoice k) (q : ℝ) :
    (∑ c : NecklaceSite k, ∑ d : NecklaceSite k, if necklaceAtom hk v = (a,b,c,d) then q else 0) =
      if (necklaceAtom hk v).1 = a ∧ (necklaceAtom hk v).2.1 = b then q else 0 := by
  generalize h : necklaceAtom hk v = w
  obtain ⟨i,j,l,m⟩ := w
  by_cases hi : i=a
  · subst i
    by_cases hj : j=b
    · subst j
      simp only [Prod.mk.injEq,true_and,ite_true]
      have hf (c : NecklaceSite k) : (∑ d : NecklaceSite k, if l=c ∧ m=d then q else 0) =
          if l=c then q else 0 := by
        by_cases hc : l=c
        · simp [hc]
        · simp [hc]
      simp_rw [hf]
      simp
    · simp [Prod.mk.injEq,hj]
  · simp [Prod.mk.injEq,hi]

theorem familyLaw_ab {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) (hp : ∑ j, p j = 1/(2*((2*k : ℕ) : ℝ)))
    (a b : NecklaceSite k) :
    (∑ c : NecklaceSite k, ∑ d : NecklaceSite k, familyLaw k p (a,b,c,d)) = necklaceLaw (2*k) (a,b) := by
  simp_rw [familyLaw_push hk]
  have he :
      (∑ c : NecklaceSite k, ∑ d : NecklaceSite k,
        ∑ v : NecklaceChoice k, if necklaceAtom hk v = (a,b,c,d) then p v.2.2 else 0) =
      ∑ v : NecklaceChoice k, ∑ c : NecklaceSite k, ∑ d : NecklaceSite k,
        if necklaceAtom hk v = (a,b,c,d) then p v.2.2 else 0 := by
    calc
      _ = ∑ c : NecklaceSite k, ∑ v : NecklaceChoice k, ∑ d : NecklaceSite k,
          if necklaceAtom hk v = (a,b,c,d) then p v.2.2 else 0 := by
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  rw [he]
  simp_rw [sum_necklaceAtom_ab hk,necklaceAtom_fst hk,necklaceAtom_snd hk]
  rw [← Finset.univ_product_univ,Finset.sum_product]
  have hc (s : NecklaceSite k) :
      (∑ u : Bool × Fin k, if s = a ∧ (if u.1 then nextSite hk s else s)=b then p u.2 else 0) =
      if s=a then
        ∑ u : Bool × Fin k, if (if u.1 then nextSite hk a else a)=b then p u.2 else 0
      else 0 := by
    by_cases h : s=a
    · subst s; simp
    · simp [h]
  rw [Finset.sum_congr (f := fun s : NecklaceSite k => ∑ u : Bool × Fin k,
      if s = a ∧ (if u.1 then nextSite hk s else s)=b then p u.2 else 0) rfl (fun s _ => hc s)]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← Finset.univ_product_univ,Finset.sum_product]
  have hb : (Finset.univ : Finset Bool) = {false,true} := by decide
  rw [hb,Finset.sum_pair (by decide)]
  unfold necklaceLaw
  have hv : ((a.val+1)%(2*k) = b.val) ↔ nextSite hk a = b := by
    change (nextSite hk a).val = b.val ↔ nextSite hk a = b
    exact Fin.val_inj
  have hd : b.val = a.val ↔ a=b := by rw [Fin.val_inj,eq_comm]
  have heq : (b.val = (a.val+1)%(2*k)) ↔ nextSite hk a = b := by rw [eq_comm]; exact hv
  simp only [Bool.false_eq_true,ite_false,ite_true,hd,heq]
  by_cases h₀ : a=b
  · subst b
    simp [hp,nextSite_ne hk a]
  · by_cases h₁ : nextSite hk a=b <;> simp [h₀,h₁,hp]

theorem familyLaw_extension {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1/(2*((2*k : ℕ) : ℝ))) :
    IsExtensionOf (necklaceLaw (2*k)) (familyLaw k p) :=
  ⟨familyLaw_nonneg hk p hp,familyLaw_ab hk p hs⟩

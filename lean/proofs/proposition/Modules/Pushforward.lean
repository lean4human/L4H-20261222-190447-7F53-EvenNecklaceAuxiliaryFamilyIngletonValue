import Target

abbrev NecklaceSite (k : ℕ) := Fin (2*k)
abbrev NecklaceAtom (k : ℕ) :=
  NecklaceSite k × NecklaceSite k × NecklaceSite k × NecklaceSite k
abbrev NecklaceChoice (k : ℕ) := NecklaceSite k × Bool × Fin k

def wrapSite {k : ℕ} (hk : 0 < k) (x : ℤ) : NecklaceSite k :=
  ⟨(x % ((2*k : ℕ) : ℤ)).toNat, by
    have hpos : (0 : ℤ) < ((2*k : ℕ) : ℤ) := by exact_mod_cast (show 0 < 2*k by omega)
    have hn := Int.emod_nonneg x hpos.ne'
    have hl := Int.emod_lt_of_pos x hpos
    omega⟩

theorem wrapSite_val {k : ℕ} (hk : 0 < k) (x : ℤ) :
    ((wrapSite hk x).val : ℤ) = x % ((2*k : ℕ) : ℤ) := by
  apply Int.toNat_of_nonneg
  have hpos : (0 : ℤ) < ((2*k : ℕ) : ℤ) := by exact_mod_cast (show 0 < 2*k by omega)
  exact Int.emod_nonneg x hpos.ne'

def nextSite {k : ℕ} (hk : 0 < k) (a : NecklaceSite k) : NecklaceSite k :=
  ⟨(a.val+1) % (2*k),Nat.mod_lt _ (by omega)⟩

def necklaceAtom {k : ℕ} (hk : 0 < k) (v : NecklaceChoice k) : NecklaceAtom k :=
  let a := v.1
  let j := v.2.2
  let e := familyOffset j
  if v.2.1 then
    (a,nextSite hk a,wrapSite hk ((a.val : ℤ)-e),wrapSite hk (((nextSite hk a).val : ℤ)+e))
  else
    (a,a,wrapSite hk ((a.val : ℤ)+e),wrapSite hk ((a.val : ℤ)-e))

theorem nextSite_ne {k : ℕ} (hk : 0 < k) (a : NecklaceSite k) : nextSite hk a ≠ a := by
  intro h
  have hval : (a.val+1)%(2*k) = a.val := congrArg Fin.val h
  by_cases ha : a.val+1 < 2*k
  · rw [Nat.mod_eq_of_lt ha] at hval; omega
  · have eq : a.val+1 = 2*k := by have := a.isLt; omega
    rw [eq,Nat.mod_self] at hval
    omega

theorem familyOffset_inj : Function.Injective familyOffset := by
  intro j l h
  unfold familyOffset at h
  split at h <;> split at h <;> omega

theorem familyOffset_small (j : ℕ) : -(j : ℤ) ≤ familyOffset j ∧ familyOffset j ≤ j := by
  unfold familyOffset
  split <;> omega

theorem familyOffset_diff {k : ℕ} (i j : Fin k) :
    -(k : ℤ) < familyOffset i - familyOffset j ∧ familyOffset i - familyOffset j < k := by
  unfold familyOffset
  split <;> split <;> have := i.isLt <;> have := j.isLt <;> omega

theorem wrapSite_offset_inj {k : ℕ} (hk : 0 < k) (a : ℤ) (i j : Fin k)
    (h : wrapSite hk (a+familyOffset i) = wrapSite hk (a+familyOffset j)) : i = j := by
  have hd := familyOffset_diff i j
  have hp : (0 : ℤ) < ((2*k : ℕ) : ℤ) := by exact_mod_cast (show 0 < 2*k by omega)
  have hc := congrArg (fun x : NecklaceSite k => (x.val : ℤ)) h
  simp only [wrapSite_val] at hc
  have he : (familyOffset i - familyOffset j) % ((2*k : ℕ) : ℤ) = 0 := by
    have hEq : a + familyOffset i - (a + familyOffset j) = familyOffset i - familyOffset j := by ring
    rw [← hEq,Int.sub_emod,hc,sub_self,Int.zero_emod]
  have hdiv := Int.dvd_of_emod_eq_zero he
  have hz : familyOffset i - familyOffset j = 0 := by
    rcases hdiv with ⟨t,ht⟩
    by_cases h0 : t=0
    · simp [h0] at ht; exact ht
    · rcases lt_or_gt_of_ne h0 with hn | hn
      · have hu : t ≤ -1 := by omega
        have hm := mul_le_mul_of_nonneg_left hu hp.le
        rw [ht] at hd
        push_cast at hm hd
        simp only [mul_neg,mul_one] at hm
        omega
      · have hu : 1 ≤ t := by omega
        have hm := mul_le_mul_of_nonneg_left hu hp.le
        rw [ht] at hd
        push_cast at hm hd
        simp only [mul_one] at hm
        omega
  exact Fin.ext (familyOffset_inj (sub_eq_zero.mp hz))

theorem necklaceAtom_eq {k : ℕ} (hk : 0 < k) (a b c d : NecklaceSite k) (j : Fin k) :
    (((b.val = a.val ∧
          (c.val : ℤ) = ((a.val : ℤ) + familyOffset j) % ((2 * k : ℕ) : ℤ) ∧
          (d.val : ℤ) = ((b.val : ℤ) - familyOffset j) % ((2 * k : ℕ) : ℤ)) ∨
        (b.val = (a.val + 1) % (2 * k) ∧
          (c.val : ℤ) = ((a.val : ℤ) - familyOffset j) % ((2 * k : ℕ) : ℤ) ∧
          (d.val : ℤ) = ((b.val : ℤ) + familyOffset j) % ((2 * k : ℕ) : ℤ)))) ↔
      necklaceAtom hk (a,false,j) = (a,b,c,d) ∨ necklaceAtom hk (a,true,j) = (a,b,c,d) := by
  have eq (x : ℤ) (z : NecklaceSite k) :
      ((z.val : ℤ) = x % ((2*k : ℕ) : ℤ)) ↔ wrapSite hk x = z := by
    rw [← wrapSite_val hk x, eq_comm]
    exact ⟨fun h => Fin.ext (by exact_mod_cast h),fun h => congrArg (fun i : NecklaceSite k => (i.val : ℤ)) h⟩
  have hb : (b.val = (a.val+1)%(2*k)) ↔ nextSite hk a = b := by
    change b.val = (nextSite hk a).val ↔ _
    rw [Fin.val_inj, eq_comm]
  simp only [necklaceAtom, Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq, true_and, Fin.val_inj, hb, eq]
  constructor
  · rintro (⟨rfl,hc,hd⟩ | ⟨rfl,hc,hd⟩)
    · exact Or.inl ⟨rfl,hc,hd⟩
    · exact Or.inr ⟨rfl,hc,hd⟩
  · rintro (⟨rfl,hc,hd⟩ | ⟨rfl,hc,hd⟩)
    · exact Or.inl ⟨rfl,hc,hd⟩
    · exact Or.inr ⟨rfl,hc,hd⟩

theorem necklaceAtom_ne {k : ℕ} (hk : 0 < k) (a : NecklaceSite k) (j : Fin k) :
    necklaceAtom hk (a,false,j) ≠ necklaceAtom hk (a,true,j) := by
  intro e
  apply nextSite_ne hk a
  exact (congrArg (fun ω : NecklaceAtom k => ω.2.1) e).symm

theorem familyLaw_push {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) (ω : NecklaceAtom k) :
    familyLaw k p ω =
      ∑ v : NecklaceChoice k, if necklaceAtom hk v = ω then p v.2.2 else 0 := by
  obtain ⟨a,b,c,d⟩ := ω
  rw [← Finset.univ_product_univ, Finset.sum_product]
  have hf (s : NecklaceSite k) :
      (∑ u : Bool × Fin k, if necklaceAtom hk (s,u) = (a,b,c,d) then p u.2 else 0) =
      if s = a then
        ∑ u : Bool × Fin k, if necklaceAtom hk (a,u) = (a,b,c,d) then p u.2 else 0
      else 0 := by
    by_cases hs : s=a
    · subst s; simp
    · rw [ite_eq_right hs]
      apply Finset.sum_eq_zero
      intro u _
      rw [ite_eq_right]
      intro e
      have h := congrArg Prod.fst e
      rcases u with ⟨b, j⟩
      cases b <;> exact hs h
  have hs' : _ := Finset.sum_congr (s₁ := Finset.univ) rfl (fun s _ => hf s)
  rw [hs']
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.univ_product_univ,Finset.sum_product,Finset.sum_comm]
  unfold familyLaw
  apply Finset.sum_congr rfl
  intro j _
  simp only [necklaceAtom_eq hk a b c d j]
  have hb : (Finset.univ : Finset Bool) = {false,true} := by decide
  rw [hb,Finset.sum_pair (by decide)]
  by_cases h₀ : necklaceAtom hk (a,false,j) = (a,b,c,d)
  · have h₁ : necklaceAtom hk (a,true,j) ≠ (a,b,c,d) :=
      fun h => necklaceAtom_ne hk a j (h₀.trans h.symm)
    simp [h₀,h₁]
  · by_cases h₁ : necklaceAtom hk (a,true,j) = (a,b,c,d) <;> simp [h₀,h₁]

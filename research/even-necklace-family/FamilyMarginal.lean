import Target

namespace NecklaceFamily

/-- Choose the unique residue with the indicated integer value modulo the positive modulus. -/
def residue (n : ℕ) (hn : 0 < n) (value : ℤ) : Fin n :=
  ⟨(value % (n : ℤ)).toNat,
    (Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega))⟩

theorem residue_val {n : ℕ} (hn : 0 < n) (value : ℤ) :
    ((residue n hn value).val : ℤ) = value % (n : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem residue_iff {n : ℕ} (hn : 0 < n) (c : Fin n) (value : ℤ) :
    (c.val : ℤ) = value % (n : ℤ) ↔ c = residue n hn value := by
  rw [← residue_val hn]
  exact Int.ofNat_inj.trans ⟨Fin.ext, fun h => congrArg Fin.val h⟩

private theorem sum_two_residues {n : ℕ} (hn : 0 < n) (x y : ℤ) (p : ℝ) :
    (∑ c : Fin n, ∑ d : Fin n,
      if (c.val : ℤ) = x % (n : ℤ) ∧ (d.val : ℤ) = y % (n : ℤ) then p else 0) = p := by
  simp only [residue_iff hn]
  calc
    _ = ∑ c : Fin n, if c = residue n hn x then p else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : c = residue n hn x
      · simp [hc, Finset.sum_ite_eq']
      · simp [hc]
    _ = _ := by simp [Finset.sum_ite_eq']

theorem offdiag_ne {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    a.val ≠ (a.val + 1) % n := by
  have ha := a.isLt
  by_cases h : a.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have heq : a.val + 1 = n := by omega
    rw [heq, Nat.mod_self]
    omega

theorem extends_necklace (k : ℕ) (hk : 2 ≤ k) (p : Fin k → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1 / (2 * ((2 * k : ℕ) : ℝ))) :
    IsExtensionOf (necklaceLaw (2 * k)) (familyLaw k p) := by
  refine ⟨fun ω => Finset.sum_nonneg (fun j _ => ?_), ?_⟩
  · split
    · exact hp j
    · exact le_rfl
  intro a b
  have hn : 0 < 2 * k := by omega
  have hdiag := offdiag_ne (n := 2 * k) (by omega) a
  unfold familyLaw necklaceLaw
  have reorder {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℝ) :
      (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
    calc
      _ = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  rw [reorder]
  by_cases h₀ : b.val = a.val
  · simp only [h₀, hdiag, true_and, false_and, or_false, ite_true]
    simp only [sum_two_residues hn, hsum]
  · by_cases h₁ : b.val = (a.val + 1) % (2 * k)
    · simp only [h₁, Ne.symm hdiag, true_and, false_and, false_or, or_true, ite_true]
      simp only [sum_two_residues hn, hsum]
    · simp [h₀, h₁]

end NecklaceFamily

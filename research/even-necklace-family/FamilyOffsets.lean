import Target

namespace NecklaceFamily

theorem offset_bounds {j k : ℕ} (hj : j < k) :
    -((k / 2 : ℕ) : ℤ) ≤ familyOffset j ∧
      familyOffset j ≤ (((k - 1) / 2 : ℕ) : ℤ) := by
  unfold familyOffset
  split <;> omega

theorem offset_injective : Function.Injective familyOffset := by
  intro i j h
  unfold familyOffset at h
  split at h <;> split at h <;> omega

theorem offset_consecutive_even (i : ℕ) :
    familyOffset (2 * i) = (i : ℤ) := by
  unfold familyOffset
  split <;> omega

theorem offset_consecutive_odd (i : ℕ) :
    familyOffset (2 * i + 1) = -((i : ℕ) : ℤ) - 1 := by
  unfold familyOffset
  split <;> omega

/-- Reduction modulo a positive integer is injective on an interval of that length. -/
private theorem emod_inj_on_interval {a b lower modulus : ℤ}
    (ha₀ : lower ≤ a) (ha₁ : a < lower + modulus)
    (hb₀ : lower ≤ b) (hb₁ : b < lower + modulus)
    (h : a % modulus = b % modulus) : a = b := by
  have heq := congrArg (fun x : ℤ => (x + -lower) % modulus) h
  simp only [Int.emod_add_emod] at heq
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ a + -lower) (by omega : a + -lower < modulus),
    Int.emod_eq_of_lt (by omega : 0 ≤ b + -lower) (by omega : b + -lower < modulus)] at heq
  omega

theorem offset_cancel_pair (i j : ℕ) :
    familyOffset i = -familyOffset j ↔
      (i = 0 ∧ j = 0) ∨ (i % 2 = 1 ∧ j = i + 1) ∨ (j % 2 = 1 ∧ i = j + 1) := by
  unfold familyOffset
  split <;> split <;> omega

theorem offset_adjacent_pair (i j : ℕ) :
    familyOffset i = -1 - familyOffset j ↔
      (i % 2 = 0 ∧ j = i + 1) ∨ (j % 2 = 0 ∧ i = j + 1) := by
  unfold familyOffset
  split <;> split <;> omega

theorem offset_cancel_mod {i j k : ℕ} (hk : 2 ≤ k) (hi : i < k) (hj : j < k) :
    familyOffset i % (2 * k : ℕ) = (-familyOffset j) % (2 * k : ℕ) ↔
      (i = 0 ∧ j = 0) ∨ (i % 2 = 1 ∧ j = i + 1) ∨ (j % 2 = 1 ∧ i = j + 1) := by
  rw [← offset_cancel_pair]
  refine ⟨fun h => ?_, fun h => congrArg (fun z : ℤ => z % ((2 * k : ℕ) : ℤ)) h⟩
  obtain ⟨hi₀, hi₁⟩ := offset_bounds hi
  obtain ⟨hj₀, hj₁⟩ := offset_bounds hj
  exact emod_inj_on_interval (lower := -((k / 2 : ℕ) : ℤ))
    (by omega) (by omega) (by omega) (by omega) h

theorem offset_adjacent_mod {i j k : ℕ} (hk : 2 ≤ k) (hi : i < k) (hj : j < k) :
    familyOffset i % (2 * k : ℕ) = (-1 - familyOffset j) % (2 * k : ℕ) ↔
      (i % 2 = 0 ∧ j = i + 1) ∨ (j % 2 = 0 ∧ i = j + 1) := by
  rw [← offset_adjacent_pair]
  refine ⟨fun h => ?_, fun h => congrArg (fun z : ℤ => z % ((2 * k : ℕ) : ℤ)) h⟩
  obtain ⟨hi₀, hi₁⟩ := offset_bounds hi
  obtain ⟨hj₀, hj₁⟩ := offset_bounds hj
  exact emod_inj_on_interval (lower := -((k / 2 : ℕ) : ℤ) - 1)
    (by omega) (by omega) (by omega) (by omega) h

theorem diag_cd_offset_injective {i j k : ℕ} (hi : i < k) (hj : j < k)
    (h : (-2 * familyOffset i) % (2 * k : ℕ) = (-2 * familyOffset j) % (2 * k : ℕ)) :
    i = j := by
  obtain ⟨hi₀, hi₁⟩ := offset_bounds hi
  obtain ⟨hj₀, hj₁⟩ := offset_bounds hj
  have heq := emod_inj_on_interval (lower := -2 * ((((k - 1) / 2 : ℕ)) : ℤ))
    (by omega) (by omega) (by omega) (by omega) h
  apply offset_injective
  omega

theorem offdiag_cd_offset_injective {i j k : ℕ} (hi : i < k) (hj : j < k)
    (h : (1 + 2 * familyOffset i) % (2 * k : ℕ) = (1 + 2 * familyOffset j) % (2 * k : ℕ)) :
    i = j := by
  obtain ⟨hi₀, hi₁⟩ := offset_bounds hi
  obtain ⟨hj₀, hj₁⟩ := offset_bounds hj
  have heq := emod_inj_on_interval (lower := 1 - 2 * ((k / 2 : ℕ) : ℤ))
    (by omega) (by omega) (by omega) (by omega) h
  apply offset_injective
  omega

theorem cd_offsets_disjoint (i j k : ℕ) :
    (-2 * familyOffset i) % (2 * k : ℕ) ≠ (1 + 2 * familyOffset j) % (2 * k : ℕ) := by
  intro h
  have hdiv : (2 : ℤ) ∣ ((2 * k : ℕ) : ℤ) := ⟨(k : ℤ), by omega⟩
  have heq := congrArg (fun z : ℤ => z % 2) h
  simp only [Int.emod_emod_of_dvd _ hdiv] at heq
  omega

end NecklaceFamily

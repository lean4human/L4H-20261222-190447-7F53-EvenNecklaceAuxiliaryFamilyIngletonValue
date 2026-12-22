import SampleAtoms
import FamilyEntropyAlgebra
import BaseEntropy

namespace NecklaceFamily

private theorem pos_shift_inj {k i j : ℕ} (hi : i < k) (hj : j < k) {a : ℤ}
    (eq : (a + familyOffset i) % (2*k : ℕ) = (a + familyOffset j) % (2*k : ℕ)) :
    i = j := by
  have eq' := Int.emod_eq_emod_iff_emod_sub_eq_zero.1 eq
  have hsub : a + familyOffset i - (a + familyOffset j) = familyOffset i - familyOffset j := by ring
  rw [hsub] at eq'
  have cancel := Int.emod_eq_emod_iff_emod_sub_eq_zero.2 eq'
  have h := congrArg (fun z : ℤ => (z + ((k / 2 : ℕ) : ℤ)) % ((2*k : ℕ) : ℤ)) cancel
  simp only [Int.emod_add_emod] at h
  obtain ⟨hi₀, hi₁⟩ := offset_bounds hi
  obtain ⟨hj₀, hj₁⟩ := offset_bounds hj
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ familyOffset i + ((k / 2 : ℕ) : ℤ))
      (by omega : familyOffset i + ((k / 2 : ℕ) : ℤ) < ((2*k : ℕ) : ℤ)),
    Int.emod_eq_of_lt (by omega : 0 ≤ familyOffset j + ((k / 2 : ℕ) : ℤ))
      (by omega : familyOffset j + ((k / 2 : ℕ) : ℤ) < ((2*k : ℕ) : ℤ))] at h
  apply offset_injective
  omega

private theorem neg_shift_inj {k i j : ℕ} (hi : i < k) (hj : j < k) {a : ℤ}
    (eq : (a - familyOffset i) % (2*k : ℕ) = (a - familyOffset j) % (2*k : ℕ)) :
    i = j := by
  have eq' := Int.emod_eq_emod_iff_emod_sub_eq_zero.1 eq
  have hsub : a - familyOffset i - (a - familyOffset j) =
      (0 + familyOffset j) - (0 + familyOffset i) := by ring
  rw [hsub] at eq'
  exact (pos_shift_inj hj hi (Int.emod_eq_emod_iff_emod_sub_eq_zero.2 eq')).symm

private def abAux {k : ℕ} (coord : Bool) (w : Atom k) :
    Fin (2*k) × Fin (2*k) × Fin (2*k) :=
  (w.1, w.2.1, if coord then w.2.2.2 else w.2.2.1)

theorem sample_abAux_inj {k : ℕ} (hk : 2 ≤ k) (coord : Bool) :
    Function.Injective (abAux coord ∘ samplingAtom hk) := by
  intro x y h
  rcases x with ⟨a, s, i⟩
  rcases y with ⟨b, t, j⟩
  have hab := congrArg Prod.fst h
  cases s <;> cases t <;> change a = b at hab <;> subst b
  · have hv := congrArg (fun z : Fin (2*k) × Fin (2*k) × Fin (2*k) => (z.2.2.val : ℤ)) h
    cases coord
    · simp only [Function.comp_apply, samplingAtom, abAux, Bool.false_eq_true, ite_false,
        residue_val] at hv
      have hj : i = j := Fin.ext (pos_shift_inj i.isLt j.isLt hv)
      subst j
      rfl
    · simp only [Function.comp_apply, samplingAtom, abAux, ite_true, residue_val] at hv
      have hj : i = j := Fin.ext (neg_shift_inj i.isLt j.isLt hv)
      subst j
      rfl
  · apply False.elim
    exact offdiag_ne (by omega) a (congrArg (fun z => z.2.1.val) h)
  · apply False.elim
    exact offdiag_ne (by omega) a (congrArg (fun z => z.2.1.val) h).symm
  · have hv := congrArg (fun z : Fin (2*k) × Fin (2*k) × Fin (2*k) => (z.2.2.val : ℤ)) h
    cases coord
    · simp only [Function.comp_apply, samplingAtom, abAux, Bool.false_eq_true, ite_false,
        residue_val] at hv
      have hj : i = j := Fin.ext (neg_shift_inj i.isLt j.isLt hv)
      subst j
      rfl
    · simp only [Function.comp_apply, samplingAtom, abAux, ite_true, residue_val] at hv
      have hj : i = j := Fin.ext (pos_shift_inj i.isLt j.isLt hv)
      subst j
      rfl

private def cdPair {k : ℕ} (w : Atom k) : Fin (2*k) × Fin (2*k) :=
  (w.2.2.1, w.2.2.2)

private def cdDiff {k : ℕ} (w : Fin (2*k) × Fin (2*k)) : ℤ :=
  ((w.2.val : ℤ) - (w.1.val : ℤ)) % ((2*k : ℕ) : ℤ)

private theorem cd_diff_false {k : ℕ} (hk : 2 ≤ k) (a : Fin (2*k)) (i : Fin k) :
    cdDiff (cdPair (samplingAtom hk (a, false, i))) =
      (-2 * familyOffset i) % ((2*k : ℕ) : ℤ) := by
  unfold cdDiff cdPair samplingAtom
  simp only [residue_val, Int.emod_sub_emod, Int.sub_emod_emod]
  congr 1
  ring

private theorem cd_diff_true {k : ℕ} (hk : 2 ≤ k) (a : Fin (2*k)) (i : Fin k) :
    cdDiff (cdPair (samplingAtom hk (a, true, i))) =
      (1 + 2 * familyOffset i) % ((2*k : ℕ) : ℤ) := by
  unfold cdDiff cdPair samplingAtom
  simp only [residue_val, Int.emod_sub_emod, Int.sub_emod_emod]
  congr 1
  ring

private theorem shift_a_inj {k : ℕ} {a b : Fin (2*k)} {v : ℤ}
    (eq : ((a.val : ℤ) + v) % (2*k : ℕ) = ((b.val : ℤ) + v) % (2*k : ℕ)) :
    a = b := by
  have h := Int.emod_eq_emod_iff_emod_sub_eq_zero.1 eq
  rw [show (a.val : ℤ) + v - ((b.val : ℤ) + v) = (a.val : ℤ) - b.val by ring] at h
  have h' := Int.emod_eq_emod_iff_emod_sub_eq_zero.2 h
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ (a.val : ℤ)) (by exact_mod_cast a.isLt),
    Int.emod_eq_of_lt (by omega : 0 ≤ (b.val : ℤ)) (by exact_mod_cast b.isLt)] at h'
  exact Fin.ext (Int.ofNat_inj.1 h')

theorem sample_cd_inj {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (cdPair ∘ samplingAtom hk) := by
  intro x y h
  rcases x with ⟨a, s, i⟩
  rcases y with ⟨b, t, j⟩
  have hd := congrArg cdDiff h
  have hc := congrArg (fun z : Fin (2*k) × Fin (2*k) => (z.1.val : ℤ)) h
  cases s <;> cases t
  · simp only [Function.comp_apply, cd_diff_false] at hd
    have hij : i = j := Fin.ext (diag_cd_offset_injective i.isLt j.isLt hd)
    subst j
    simp only [Function.comp_apply, cdPair, samplingAtom, residue_val] at hc
    have hab := shift_a_inj hc
    subst b
    rfl
  · simp only [Function.comp_apply, cd_diff_false, cd_diff_true] at hd
    exact (cd_offsets_disjoint i j k hd).elim
  · simp only [Function.comp_apply, cd_diff_false, cd_diff_true] at hd
    exact (cd_offsets_disjoint j i k hd.symm).elim
  · simp only [Function.comp_apply, cd_diff_true] at hd
    have hij : i = j := Fin.ext (offdiag_cd_offset_injective i.isLt j.isLt hd)
    subst j
    simp only [Function.comp_apply, cdPair, samplingAtom, residue_val] at hc
    have shift : ((a.val : ℤ) + -familyOffset i) % (2*k : ℕ) =
        ((b.val : ℤ) + -familyOffset i) % (2*k : ℕ) := by simpa only [sub_eq_add_neg] using hc
    have hab := shift_a_inj shift
    subst b
    rfl

/-- All three fine projections preserve the full option entropy. -/
theorem entropy_fine_projections {k : ℕ} (hk : 2 ≤ k) (p : Fin k → ℝ) :
    (∀ coord : Bool, entropyOfMap (familyLaw k p) (abAux coord) =
      ∑ u : SamplingIndex k, Real.negMulLog (p u.2.2)) ∧
    entropyOfMap (familyLaw k p) cdPair =
      ∑ u : SamplingIndex k, Real.negMulLog (p u.2.2) := by
  rw [familyLaw_eq_pushMass hk p]
  constructor
  · intro coord
    rw [entropy_map_pushMass, entropy_map_of_injective _ _ (sample_abAux_inj hk coord)]
  · rw [entropy_map_pushMass, entropy_map_of_injective _ _ (sample_cd_inj hk)]

theorem sampling_entropy {k : ℕ} (hk : 2 ≤ k) (p : Fin k → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1 / (2 * ((2*k : ℕ) : ℝ))) :
    (∑ u : SamplingIndex k, Real.negMulLog (p u.2.2)) =
      Real.log (2 * ((2*k : ℕ) : ℝ)) +
      ∑ j : Fin k, Real.negMulLog (2 * ((2*k : ℕ) : ℝ) * p j) := by
  let t : ℝ := 2 * ((2*k : ℕ) : ℝ)
  have ht : 0 < t := by
    dsimp [t]
    have h : 0 < (2*k : ℕ) := by omega
    exact mul_pos (by norm_num) (by exact_mod_cast h)
  have hx : ∀ j, 0 ≤ t * p j := fun j => mul_nonneg ht.le (hp j)
  have hsx : ∑ j, t * p j = 1 := by
    rw [← Finset.mul_sum]
    change t * (∑ j, p j) = 1
    rw [show ∑ j, p j = 1 / t from hsum]
    field_simp
  have hcancel (j : Fin k) : t * p j / t = p j := by
    field_simp
  have hs := sum_negMulLog_div (fun j => t * p j) hx ht
  simp only [hcancel, hsx] at hs
  calc
    _ = t * ∑ j, Real.negMulLog (p j) := by
      simp only [Fintype.sum_prod_type, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [t]
      ring
    _ = _ := by
      rw [hs]
      change t * ((∑ j, Real.negMulLog (t * p j)) / t + 1 / t * Real.log t) =
        Real.log t + ∑ j, Real.negMulLog (t * p j)
      field_simp
      exact add_comm _ _

theorem family_base_entropies {k : ℕ} (hk : 2 ≤ k) (p : Fin k → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1 / (2 * ((2*k : ℕ) : ℝ))) :
    entropyOfMap (familyLaw k p) (fun w => w.1) = Real.log ((2*k : ℕ) : ℝ) ∧
    entropyOfMap (familyLaw k p) (fun w => w.2.1) = Real.log ((2*k : ℕ) : ℝ) ∧
    entropyOfMap (familyLaw k p) (fun w => (w.1, w.2.1)) = Real.log (2 * ((2*k : ℕ) : ℝ)) := by
  have h := extends_necklace k hk p hp hsum
  obtain ⟨_, _, _, hA, hB, hAB⟩ := necklace_uniform_entropies (2*k) (by omega)
  exact ⟨(entropy_factor_pair h Prod.fst).trans hA, (entropy_factor_pair h Prod.snd).trans hB,
    (entropy_factor_pair h id).trans hAB⟩

/-- After the other projections are evaluated, the two mixed projection types
give the remaining entropy identity in the family objective. -/
theorem family_objective_of_mixed_entropies {k : ℕ} (hk : 2 ≤ k) (p : Fin k → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1 / (2 * ((2*k : ℕ) : ℝ)))
    (hMixed :
      entropyOfMap (familyLaw k p) (fun w => (w.1, w.2.2.1)) +
      entropyOfMap (familyLaw k p) (fun w => (w.2.1, w.2.2.1)) +
      entropyOfMap (familyLaw k p) (fun w => (w.1, w.2.2.2)) +
      entropyOfMap (familyLaw k p) (fun w => (w.2.1, w.2.2.2)) =
      4 * Real.log (2 * ((2*k : ℕ) : ℝ)) +
      2 * ∑ i ∈ Finset.range k, Real.negMulLog
        (extendWeights k (fun j => 2 * ((2*k : ℕ) : ℝ) * p j) i +
          extendWeights k (fun j => 2 * ((2*k : ℕ) : ℝ) * p j) (i+1)) +
      Real.negMulLog
        (extendWeights k (fun j => 2 * ((2*k : ℕ) : ℝ) * p j) 0 +
          extendWeights k (fun j => 2 * ((2*k : ℕ) : ℝ) * p j) 0)) :
    ingletonValue (familyLaw k p) = familyObjective k (fun j => 2 * ((2*k : ℕ) : ℝ) * p j) := by
  let x : Fin k → ℝ := fun j => 2 * ((2*k : ℕ) : ℝ) * p j
  obtain ⟨hA, hB, hAB⟩ := family_base_entropies hk p hp hsum
  obtain ⟨hABaux, hCD⟩ := entropy_fine_projections hk p
  have hCommon := sampling_entropy hk p hp hsum
  have hABC : entropyOfMap (familyLaw k p) (fun w => (w.1, w.2.1, w.2.2.1)) =
      Real.log (2 * ((2*k : ℕ) : ℝ)) + ∑ j : Fin k, Real.negMulLog (x j) :=
    (hABaux false).trans hCommon
  have hABD : entropyOfMap (familyLaw k p) (fun w => (w.1, w.2.1, w.2.2.2)) =
      Real.log (2 * ((2*k : ℕ) : ℝ)) + ∑ j : Fin k, Real.negMulLog (x j) :=
    (hABaux true).trans hCommon
  have hCD' : entropyOfMap (familyLaw k p) (fun w => (w.2.2.1, w.2.2.2)) =
      Real.log (2 * ((2*k : ℕ) : ℝ)) + ∑ j : Fin k, Real.negMulLog (x j) :=
    hCD.trans hCommon
  have hweights : (∑ i ∈ Finset.range k, Real.negMulLog (extendWeights k x i)) =
      ∑ j : Fin k, Real.negMulLog (x j) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp [extendWeights]
  refine objective_of_entropy_sums hk _ x ?_ hAB hMixed ?_
  · change entropyOfMap (familyLaw k p) (fun w => w.1) +
      entropyOfMap (familyLaw k p) (fun w => w.2.1) = _
    rw [hA, hB]
    ring
  · change entropyOfMap (familyLaw k p) (fun w => (w.1, w.2.1, w.2.2.1)) +
      entropyOfMap (familyLaw k p) (fun w => (w.1, w.2.1, w.2.2.2)) +
      entropyOfMap (familyLaw k p) (fun w => (w.2.2.1, w.2.2.2)) = _
    rw [hABC, hABD, hCD', hweights]
    ring

end NecklaceFamily

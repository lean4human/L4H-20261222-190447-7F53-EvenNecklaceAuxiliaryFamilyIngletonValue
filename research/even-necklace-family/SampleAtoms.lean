import FamilyMarginal
import FamilyOffsets
import PushforwardEntropy

namespace NecklaceFamily

abbrev Atom (k : ℕ) := Fin (2 * k) × Fin (2 * k) × Fin (2 * k) × Fin (2 * k)
abbrev SamplingIndex (k : ℕ) := Fin (2 * k) × Bool × Fin k

def samplingAtom {k : ℕ} (hk : 2 ≤ k) : SamplingIndex k → Atom k
  | (a, false, j) =>
      (a, a, residue (2 * k) (by omega) ((a.val : ℤ) + familyOffset j),
        residue (2 * k) (by omega) ((a.val : ℤ) - familyOffset j))
  | (a, true, j) =>
      (a, ⟨(a.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩,
        residue (2 * k) (by omega) ((a.val : ℤ) - familyOffset j),
        residue (2 * k) (by omega) ((a.val : ℤ) + 1 + familyOffset j))

private theorem atom_first {k : ℕ} (hk : 2 ≤ k) (a : Fin (2 * k)) (s : Bool) (j : Fin k) :
    (samplingAtom hk (a, s, j)).1 = a := by
  cases s <;> rfl

private theorem atom_match_false {k : ℕ} (hk : 2 ≤ k) (a b c d : Fin (2*k)) (j : Fin k) :
    samplingAtom hk (a, false, j) = (a, b, c, d) ↔ b.val = a.val ∧
      (c.val : ℤ) = ((a.val : ℤ) + familyOffset j) % ((2*k : ℕ) : ℤ) ∧
      (d.val : ℤ) = ((b.val : ℤ) - familyOffset j) % ((2*k : ℕ) : ℤ) := by
  have hn : 0 < 2 * k := by omega
  rw [residue_iff hn, residue_iff hn]
  constructor
  · intro h
    have hb : a = b := congrArg (fun w : Atom k => w.2.1) h
    subst b
    refine ⟨rfl, ?_, ?_⟩
    · exact (congrArg (fun w : Atom k => w.2.2.1) h).symm
    · exact (congrArg (fun w : Atom k => w.2.2.2) h).symm
  · rintro ⟨hb, hc, hd⟩
    have eq : b = a := Fin.ext hb
    subst b
    subst c
    subst d
    rfl

private theorem atom_match_true {k : ℕ} (hk : 2 ≤ k) (a b c d : Fin (2*k)) (j : Fin k) :
    samplingAtom hk (a, true, j) = (a, b, c, d) ↔ b.val = (a.val + 1) % (2*k) ∧
      (c.val : ℤ) = ((a.val : ℤ) - familyOffset j) % ((2*k : ℕ) : ℤ) ∧
      (d.val : ℤ) = ((b.val : ℤ) + familyOffset j) % ((2*k : ℕ) : ℤ) := by
  have hn : 0 < 2 * k := by omega
  constructor
  · intro h
    have hb := congrArg (fun w : Atom k => w.2.1.val) h
    have hc := congrArg (fun w : Atom k => (w.2.2.1.val : ℤ)) h
    have hd := congrArg (fun w : Atom k => (w.2.2.2.val : ℤ)) h
    change (a.val + 1) % (2*k) = b.val at hb
    change ((residue (2 * k) hn ((a.val : ℤ) - familyOffset j)).val : ℤ) = c.val at hc
    change ((residue (2 * k) hn ((a.val : ℤ) + 1 + familyOffset j)).val : ℤ) = d.val at hd
    refine ⟨hb.symm, ?_, ?_⟩
    · rw [residue_val] at hc
      exact hc.symm
    · rw [residue_val] at hd
      rw [← hb, Int.natCast_mod, Nat.cast_add, Nat.cast_one, Int.emod_add_emod]
      exact hd.symm
  · rintro ⟨hb, hc, hd⟩
    let aStep : Fin (2 * k) := ⟨(a.val + 1) % (2 * k), Nat.mod_lt _ hn⟩
    have heq : b = aStep := Fin.ext hb
    subst b
    rw [residue_iff hn] at hc
    have hd' : d = residue (2 * k) hn ((a.val : ℤ) + 1 + familyOffset j) := by
      apply (residue_iff hn d _).1
      rw [hd]
      dsimp [aStep]
      exact Int.emod_add_emod _ _ _
    subst c
    subst d
    rfl

theorem familyLaw_eq_pushMass {k : ℕ} (hk : 2 ≤ k) (p : Fin k → ℝ) :
    familyLaw k p = pushMass (fun sample : SamplingIndex k => p sample.2.2) (samplingAtom hk) := by
  classical
  funext w
  rcases w with ⟨a, b, c, d⟩
  unfold familyLaw pushMass
  simp only [Fintype.sum_prod_type]
  have restrictFirst (s : Bool) (j : Fin k) :
      (∑ u : Fin (2*k), if samplingAtom hk (u, s, j) = (a, b, c, d) then p j else 0) =
        if samplingAtom hk (a, s, j) = (a, b, c, d) then p j else 0 := by
    calc
      _ = ∑ u : Fin (2*k), if u = a then
          (if samplingAtom hk (u, s, j) = (a, b, c, d) then p j else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases hu : u = a
        · simp [hu]
        · have diff : samplingAtom hk (u, s, j) ≠ (a, b, c, d) := by
            intro h
            apply hu
            rw [← atom_first hk u s j]
            exact congrArg Prod.fst h
          simp [hu, diff]
      _ = _ := by simp [Finset.sum_ite_eq']
  have reorder (f : Fin (2*k) → Bool → Fin k → ℝ) :
      (∑ u, ∑ s, ∑ j, f u s j) = ∑ j, ∑ s, ∑ u, f u s j := by
    calc
      _ = ∑ u, ∑ j, ∑ s, f u s j :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ j, ∑ u, ∑ s, f u s j := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [reorder]
  apply Finset.sum_congr rfl
  intro j _
  simp only [restrictFirst, Fintype.sum_bool, atom_match_false, atom_match_true]
  by_cases h₀ : b.val = a.val
  · simp [h₀, offdiag_ne (by omega) a]
  · by_cases h₁ : b.val = (a.val + 1) % (2*k)
    · simp [h₁, Ne.symm (offdiag_ne (by omega) a)]
    · simp [h₀, h₁]

end NecklaceFamily

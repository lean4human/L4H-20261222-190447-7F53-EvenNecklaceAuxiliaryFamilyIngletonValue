import Target

namespace NecklaceFamily

noncomputable def pushMass {U V : Type} [Fintype U] [DecidableEq V]
    (p : U → ℝ) (f : U → V) (v : V) : ℝ :=
  ∑ u, if f u = v then p u else 0

theorem entropy_map_pushMass {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (p : U → ℝ) (f : U → V) (g : V → W) :
    entropyOfMap (pushMass p f) g = entropyOfMap p (g ∘ f) := by
  unfold entropyOfMap
  apply Finset.sum_congr rfl
  intro w _
  apply congrArg Real.negMulLog
  simp only [pushMass, Finset.sum_filter, Function.comp_apply]
  calc
    _ = ∑ v : V, ∑ u : U, if g v = w then (if f u = v then p u else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : g v = w <;> simp [h]
    _ = ∑ u : U, ∑ v : V, if f u = v then (if g v = w then p u else 0) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      by_cases h₀ : g v = w <;> by_cases h₁ : f u = v <;> simp [h₀, h₁]
    _ = _ := by simp [Finset.sum_ite_eq]

theorem entropy_map_of_injective {U V : Type} [Fintype U] [Fintype V] [DecidableEq V]
    (p : U → ℝ) (f : U → V) (hf : Function.Injective f) :
    entropyOfMap p f = ∑ u, Real.negMulLog (p u) := by
  classical
  unfold entropyOfMap
  let img : Finset V := Finset.univ.image f
  have zeroOutside (v : V) (hv : v ∉ img) : pushMass p f v = 0 := by
    unfold pushMass
    apply Finset.sum_eq_zero
    intro u _
    have h : f u ≠ v := by
      intro eq
      apply hv
      exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, eq⟩
    simp [h]
  have onImage (u : U) : pushMass p f (f u) = p u := by
    simp [pushMass, hf.eq_iff, Finset.sum_ite_eq']
  simp only [Finset.sum_filter]
  change (∑ v, Real.negMulLog (pushMass p f v)) = _
  calc
    _ = ∑ v ∈ img, Real.negMulLog (pushMass p f v) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv
      simp [zeroOutside v hv]
    _ = ∑ u : U, Real.negMulLog (pushMass p f (f u)) := by
      exact Finset.sum_image (fun _ _ _ _ heq => hf heq)
    _ = _ := by simp only [onImage]

theorem entropy_factor_pair {A B C D E : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [DecidableEq E]
    {p : A × B × C × D → ℝ} {q : A × B → ℝ}
    (h : IsExtensionOf q p) (f : A × B → E) :
    entropyOfMap p (fun w => f (w.1, w.2.1)) = entropyOfMap q f := by
  unfold entropyOfMap
  apply Finset.sum_congr rfl
  intro y _
  apply congrArg Real.negMulLog
  simp only [Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases heq : f (a, b) = y <;> simp [heq, h.2]

end NecklaceFamily

import Target
import Adjacent
import InjectiveProjections
import Uniform
import Scaling

open scoped BigOperators

private theorem uniformEntropy (m : ℝ) (hm : m ≠ 0) :
    m * Real.negMulLog (1/m) = Real.log m := by
  rw [Real.negMulLog,one_div,Real.log_inv]
  field_simp

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk p hnonneg hs
  have hpos : 0 < k := by omega
  refine ⟨familyLaw_extension hpos p hnonneg hs, ?_⟩
  let n : ℝ := (2*k : ℕ)
  let m : ℝ := 2*n
  have hn : 0 < n := by dsimp [n]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  change ∑ j, p j = 1/m at hs
  change ingletonValue (familyLaw k p) = familyObjective k (fun j => m*p j)
  rw [scaleEntropyObjective p m]
  unfold ingletonValue mutualInfoOf condMutualInfoOf
  have ha := entropyA hpos p
  have hb := entropyB hpos p
  have hab := entropyAB hpos p
  have hac := entropyAC hpos p
  have had := entropyAD hpos p
  have hbc := entropyBC hpos p
  have hbd := entropyBD hpos p
  have habc := entropyABC hpos p
  have habd := entropyABD hpos p
  have hcd := entropyCD hpos p
  rw [entropyTagAC hk] at hac
  rw [entropyTagAD hk] at had
  rw [entropyTagBC hk] at hbc
  rw [entropyTagBD hk] at hbd
  rw [ha,hb,hab,hac,had,hbc,hbd,habc,habd,hcd]
  have hmerge := pairedEntropySum hk p
  have hnMass : 2 * (∑ j, p j) = 1/n := by
    rw [hs]
    dsimp [m]
    field_simp
  have ha' : n * Real.negMulLog (2 * ∑ j, p j) = Real.log n := by
    rw [hnMass]
    exact uniformEntropy n hn.ne'
  have hab' : m * Real.negMulLog (∑ j, p j) = Real.log m := by
    rw [hs]
    exact uniformEntropy m hm.ne'
  have hsJ : (∑ j, p j) * Real.negMulLog m = -Real.log m := by
    rw [hs,Real.negMulLog]
    field_simp
  have hlog : Real.log m = Real.log 2 + Real.log n :=
    Real.log_mul (by norm_num) hn.ne'
  rw [entropyC hpos p,entropyD hpos p]
  have hna : ((2*k : ℕ) : ℝ) * Real.negMulLog (2*∑ j,p j) = Real.log n := ha'
  have hma : 2 * ((2*k : ℕ) : ℝ) * Real.negMulLog (∑ j,p j) = Real.log m := hab'
  rw [hna,hma,hsJ,show Real.negMulLog 2 = -(2 : ℝ) * Real.log 2 from rfl]
  have hc := congrArg (fun z => m*z) hmerge
  dsimp [m,n] at hlog hc ⊢
  ring_nf at hlog hc ⊢
  linarith only [hlog,hc]

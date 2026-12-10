-- trureturing-ref: 127a4c4469f9961df7d842b65d95551a569210a7
import Target
import D5.S3.Analytic.Hunter.NCHunterKernelRigidity

open scoped BigOperators InnerProductSpace

private theorem hunterCoefficient_eq {n k : ℕ} (w : Fin k → Fin n) :
    GVHunterTarget.coefficient w = GVHunter.coefficient w := by
  unfold GVHunterTarget.coefficient GVHunter.coefficient
  apply congrArg (fun x : ℂ => x / (Nat.factorial k : ℂ))
  refine Finset.prod_congr ?_ ?_
  · ext i
    simp only [Finset.mem_univ]
  · intro i _
    exact congrArg
      (fun decEq : DecidableEq (Fin n) =>
        (Nat.factorial (@Multiset.count (Fin n) decEq i (List.ofFn w)) : ℂ))
      (Subsingleton.elim _ _)

private theorem hunterNchs_eq {A : Type*} [Ring A] [Algebra ℂ A]
    (n k : ℕ) (X : Fin n → A) :
    GVHunterTarget.nchs n k X = GVHunter.nchs n k X := by
  unfold GVHunterTarget.nchs GVHunter.nchs
  refine Finset.sum_congr ?_ ?_
  · ext w
    simp only [Finset.mem_univ]
  · intro w _
    simp only [hunterCoefficient_eq, GVHunterTarget.wordEval, GVHunter.wordEval]

private theorem hunterMu_eq (n d : ℕ) : GVHunterTarget.mu n d = GVHunter.mu n d := by
  unfold GVHunterTarget.mu GVHunter.mu
  split_ifs <;> rfl

private theorem hunterResidual_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (n d : ℕ) (X : Fin n → H →L[ℂ] H) :
    GVHunterTarget.residual n d X = GVHunter.residual n d X := by
  simp only [GVHunterTarget.residual, GVHunter.residual, hunterNchs_eq, hunterMu_eq]

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, GVHunter.claim, hunterResidual_eq] using GVHunter.result

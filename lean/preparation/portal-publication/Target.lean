import Mathlib

open scoped BigOperators InnerProductSpace

/-- The operators in a word multiply in order of their positions. -/
noncomputable def GVHunterTarget.wordEval {n k : ℕ} {A : Type*} [Monoid A]
    (X : Fin n → A) (w : Fin k → Fin n) : A :=
  (List.ofFn (fun j => X (w j))).prod

/-- The reciprocal of the number of words with these letter multiplicities. -/
noncomputable def GVHunterTarget.coefficient {n k : ℕ} (w : Fin k → Fin n) : ℂ :=
  let letters : Multiset (Fin n) := List.ofFn w
  (∏ i : Fin n, (Nat.factorial (letters.count i) : ℂ)) / (Nat.factorial k : ℂ)

/-- The fully symmetrized lift of the complete homogeneous symmetric polynomial. -/
noncomputable def GVHunterTarget.nchs {A : Type*} [Ring A] [Algebra ℂ A]
    (n k : ℕ) (X : Fin n → A) : A :=
  ∑ w : Fin k → Fin n, GVHunterTarget.coefficient w • GVHunterTarget.wordEval X w

/-- The sharp lower bound coefficient in Garcia and Volčič, Theorem 1.1(ii). -/
noncomputable def GVHunterTarget.mu (n d : ℕ) : ℝ := by
  classical
  exact
    if n = 1 then 1 else
    if Odd d then
      (Nat.choose (n - 1 + 2 * d) (2 * d) : ℝ) /
        ((Nat.choose (n - 1 + d) d : ℝ) * ((Nat.choose (n - 1 + d) d : ℝ) + 1))
    else
      (Nat.choose (n - 1 + 2 * d) (2 * d) : ℝ) /
        ((Nat.choose (n - 1 + d) d : ℝ) * ((Nat.choose (n - 1 + d) d : ℝ) + n - 1))

noncomputable def GVHunterTarget.residual {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (n d : ℕ) (X : Fin n → H →L[ℂ] H) : H →L[ℂ] H :=
  GVHunterTarget.nchs n (2 * d) X - (GVHunterTarget.mu n d : ℂ) • ∑ i : Fin n, X i ^ (2 * d)

/-- Garcia and Volčič, Conjecture 4.5. -/
def wishpool_target_prop : Prop :=
  ∀ (n d : ℕ), 2 ≤ n → 2 ≤ d →
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X : Fin n → H →L[ℂ] H), (∀ i, IsSelfAdjoint (X i)) →
    LinearMap.ker (GVHunterTarget.residual n d X).toLinearMap =
      ⨅ i : Fin n, LinearMap.ker (X i).toLinearMap

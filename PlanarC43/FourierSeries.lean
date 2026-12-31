import PlanarC43.Fourier

noncomputable section
namespace PlanarC43

/-- Exponential decay is dominated by a
    geometric sequence of ratio 1/2. -/
theorem exp_neg_nat_le_half_pow (m : ℕ) :
    Real.exp (-(m : ℝ)) ≤ (1 / 2 : ℝ)^m := by
  have hhalf : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos 1)).2
    linarith [Real.add_one_le_exp (1 : ℝ)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,
      show -((m : ℝ) + 1) =
        -(m : ℝ) + (-1) by ring,
      Real.exp_add, pow_succ]
    exact mul_le_mul ih hhalf
      (Real.exp_pos _).le (by positivity)

/-- Weighted contribution of one Fourier mode. -/
def tailTerm (s : ℝ) (m : ℕ) : ℝ :=
  ((m : ℝ) + 3) *
    Real.exp (-(((m : ℝ) + 2)^2 - 1) * s)

/-- Uniform geometric domination of the
    weighted Fourier modes. -/
theorem tail_term_bound
    (s : ℝ) (hs : 1 ≤ s) (m : ℕ) :
    tailTerm s m ≤
      3 * Real.exp (-3*s) * (1 / 2 : ℝ)^m := by
  have hm : 0 ≤ (m : ℝ) := by positivity
  have hs0 : 0 ≤ s := by linarith
  have hgap :
      3 + 2*(m : ℝ) ≤ ((m : ℝ)+2)^2-1 := by
    nlinarith [sq_nonneg (m : ℝ)]
  have h1 := mul_le_mul_of_nonneg_right hgap hs0
  have h2 := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 2*(m : ℝ) by positivity)
  have hexp :
      -(((m : ℝ)+2)^2-1)*s ≤
        -3*s-2*(m : ℝ) := by
    nlinarith only [h1, h2]
  have hweight :
      (m : ℝ)+3 ≤ 3*Real.exp (m : ℝ) := by
    linarith [Real.add_one_le_exp (m : ℝ)]
  have hE :
      Real.exp (m : ℝ) *
        Real.exp (-3*s-2*(m : ℝ)) =
      Real.exp (-3*s) * Real.exp (-(m : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold tailTerm
  calc
    _ ≤ ((m : ℝ)+3) *
        Real.exp (-3*s-2*(m : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr hexp) (by positivity)
    _ ≤ (3*Real.exp (m : ℝ)) *
        Real.exp (-3*s-2*(m : ℝ)) :=
      mul_le_mul_of_nonneg_right hweight
        (Real.exp_pos _).le
    _ = 3*Real.exp (-3*s) *
        Real.exp (-(m : ℝ)) := by
      rw [mul_assoc, hE, ← mul_assoc]
    _ ≤ 3*Real.exp (-3*s) *
        (1/2 : ℝ)^m :=
      mul_le_mul_of_nonneg_left
        (exp_neg_nat_le_half_pow m) (by positivity)

/-- Summability and uniform cubic decay of
    the complete weighted spectral tail. -/
theorem spectral_tail_bound
    (s : ℝ) (hs : 1 ≤ s) :
    Summable (tailTerm s) ∧
      (∑' m : ℕ, tailTerm s m) ≤
        6 * Real.exp (-3*s) := by
  have hgeom :
      HasSum
        (fun m : ℕ =>
          3*Real.exp (-3*s)*(1/2 : ℝ)^m)
        (6*Real.exp (-3*s)) := by
    convert
      hasSum_geometric_two.mul_left
        (3*Real.exp (-3*s)) using 1 <;> ring
  have hsum : Summable (tailTerm s) :=
    Summable.of_nonneg_of_le
      (fun m => by unfold tailTerm; positivity)
      (tail_term_bound s hs)
      hgeom.summable
  refine ⟨hsum, ?_⟩
  calc
    (∑' m : ℕ, tailTerm s m) ≤
        ∑' m : ℕ,
          3*Real.exp (-3*s)*(1/2 : ℝ)^m :=
      Summable.tsum_le_tsum
        (tail_term_bound s hs)
        hsum hgeom.summable
    _ = 6*Real.exp (-3*s) := hgeom.tsum_eq

#print axioms exp_neg_nat_le_half_pow
#print axioms tail_term_bound
#print axioms spectral_tail_bound

end PlanarC43

import PlanarC43.FourierCoefficients

noncomputable section
open MeasureTheory Set
open scoped Interval

namespace PlanarC43

/-- A uniform bound for an unnormalized
    Fourier coefficient. -/
theorem rawFourierCoeff_abs_le
    (k : ℝ → ℝ → ℝ)
    (n : ℕ) (φ t M : ℝ)
    (hb : ∀ θ : ℝ, |k t θ| ≤ M) :
    |rawFourierCoeff k n φ t| ≤
      M * (2 * Real.pi) := by

  have h :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 2 * Real.pi) (C := M)
      (f := fun θ =>
        Real.cos ((n : ℝ)*θ + φ) * k t θ)
      (by
        intro θ _
        rw [Real.norm_eq_abs, abs_mul]
        have hc :
            |Real.cos ((n : ℝ)*θ + φ)| ≤ 1 :=
          abs_le.mpr
            ⟨Real.neg_one_le_cos _,
              Real.cos_le_one _⟩
        calc
          _ ≤ 1 * |k t θ| :=
            mul_le_mul_of_nonneg_right
              hc (abs_nonneg _)
          _ ≤ M := by simpa using hb θ)

  simpa only [rawFourierCoeff, Real.norm_eq_abs,
    sub_zero, abs_of_nonneg
      (show 0 ≤ 2 * Real.pi by positivity)]
    using h


/-- The actual zeroth Fourier coefficient
    vanishes for bounded heat solutions. -/
theorem heat_mean_zero
    (k : ℝ → ℝ → ℝ)
    (hk : ContDiffOn ℝ 2
      (fun z : ℝ × ℝ => k z.1 z.2)
      {z : ℝ × ℝ | 0 < z.1})
    (hp : ∀ t θ : ℝ,
      k t (θ + 2*Real.pi) = k t θ)
    (hheat : HeatEquation k)
    (M : ℝ)
    (hb : ∀ t θ : ℝ, 1 ≤ t →
      |k t θ| ≤ M) :
    ∀ t : ℝ, 0 < t →
      rawFourierCoeff k 0 0 t = 0 := by

  have hode (t : ℝ) (ht : 0 < t) :
      HasDerivAt (rawFourierCoeff k 0 0)
        (rawFourierCoeff k 0 0 t) t := by
    simpa using
      heat_coefficient_ode k hk hp hheat 0 0 t ht

  exact bounded_mean_mode
    (rawFourierCoeff k 0 0)
    (M * (2 * Real.pi))
    hode
    (fun t ht =>
      rawFourierCoeff_abs_le k 0 0 t M
        (fun θ => hb t θ ht))


/-- The actual first Fourier coefficients
    are independent of time. -/
theorem heat_first_mode_constant
    (k : ℝ → ℝ → ℝ)
    (hk : ContDiffOn ℝ 2
      (fun z : ℝ × ℝ => k z.1 z.2)
      {z : ℝ × ℝ | 0 < z.1})
    (hp : ∀ t θ : ℝ,
      k t (θ + 2*Real.pi) = k t θ)
    (hheat : HeatEquation k)
    (φ t : ℝ) (ht : 0 < t) :
    rawFourierCoeff k 1 φ t =
      rawFourierCoeff k 1 φ 1 := by

  simpa using
    heat_coefficient_evolution
      k hk hp hheat 1 φ t ht


/-- Weighted absolute Fourier coefficients,
    starting at frequency two. -/
def weightedRawCoeff
    (k : ℝ → ℝ → ℝ)
    (φ t : ℝ) (m : ℕ) : ℝ :=
  ((m : ℝ) + 3) *
    |rawFourierCoeff k (m + 2) φ t|


/-- Quantitative decay and absolute summability
    of the actual Fourier coefficients. -/
theorem heat_weighted_tail
    (k : ℝ → ℝ → ℝ)
    (hk : ContDiffOn ℝ 2
      (fun z : ℝ × ℝ => k z.1 z.2)
      {z : ℝ × ℝ | 0 < z.1})
    (hp : ∀ t θ : ℝ,
      k t (θ + 2*Real.pi) = k t θ)
    (hheat : HeatEquation k)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hb : ∀ θ : ℝ, |k 1 θ| ≤ ε)
    (φ t : ℝ) (ht : 2 ≤ t) :
    Summable (weightedRawCoeff k φ t) ∧
      (∑' m : ℕ, weightedRawCoeff k φ t m) ≤
        12 * Real.pi * ε *
          Real.exp (-3*(t-1)) := by

  let A : ℝ := ε * (2 * Real.pi)

  have hA : 0 ≤ A := by
    dsimp [A]
    positivity

  have hs : 1 ≤ t - 1 := by linarith

  have hspec := spectral_tail_bound (t-1) hs

  have hpoint (m : ℕ) :
      weightedRawCoeff k φ t m ≤
        A * tailTerm (t-1) m := by

    have hevol :=
      heat_coefficient_evolution k hk hp hheat
        (m+2) φ t (by linarith)

    have hexp :
        (1 - ((m+2 : ℕ) : ℝ)^2)*(t-1) =
          -(((m : ℝ)+2)^2-1)*(t-1) := by
      push_cast
      ring

    have hinitial :
        |rawFourierCoeff k (m+2) φ 1| ≤ A :=
      rawFourierCoeff_abs_le k (m+2) φ 1 ε hb

    unfold weightedRawCoeff tailTerm
    rw [hevol, hexp, abs_mul,
      abs_of_pos (Real.exp_pos _)]

    calc
      _ =
          |rawFourierCoeff k (m+2) φ 1| *
          (((m : ℝ)+3) *
            Real.exp
              (-(((m : ℝ)+2)^2-1)*(t-1))) := by
        ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          hinitial (by positivity)

  have hmajor :
      HasSum
        (fun m : ℕ => A * tailTerm (t-1) m)
        (A * (∑' m : ℕ, tailTerm (t-1) m)) :=
    hspec.1.hasSum.mul_left A

  have hsum :
      Summable (weightedRawCoeff k φ t) :=
    Summable.of_nonneg_of_le
      (fun m => by
        unfold weightedRawCoeff
        positivity)
      hpoint hmajor.summable

  refine ⟨hsum, ?_⟩
  calc
    (∑' m : ℕ, weightedRawCoeff k φ t m) ≤
        ∑' m : ℕ, A * tailTerm (t-1) m :=
      Summable.tsum_le_tsum
        hpoint hsum hmajor.summable

    _ = A * (∑' m : ℕ, tailTerm (t-1) m) :=
      hmajor.tsum_eq

    _ ≤ A * (6 * Real.exp (-3*(t-1))) :=
      mul_le_mul_of_nonneg_left hspec.2 hA

    _ = 12 * Real.pi * ε *
        Real.exp (-3*(t-1)) := by
      dsimp [A]
      ring


#print axioms rawFourierCoeff_abs_le
#print axioms heat_mean_zero
#print axioms heat_first_mode_constant
#print axioms heat_weighted_tail

end PlanarC43

import PlanarC43.FourierTailAssembly

noncomputable section
open MeasureTheory Set AddCircle ContinuousMap
open scoped Interval

namespace PlanarC43

local instance : Fact (0 < (2 * Real.pi : ℝ)) :=
  ⟨by positivity⟩


/-- Fourier monomials on the circle of period 2π. -/
theorem fourier_eval_two_pi
    (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle (2 * Real.pi)) =
      (Real.cos ((n : ℝ)*x) : ℂ) +
        (Real.sin ((n : ℝ)*x) : ℂ)*Complex.I := by
  rw [fourier_coe_apply]

  have hpi : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

  have hexp :
      (2 : ℂ) * (Real.pi : ℂ) *
        Complex.I * (n : ℂ) * (x : ℂ) /
        ((2 * Real.pi : ℝ) : ℂ) =
      (((n : ℝ)*x : ℝ) : ℂ) *
        Complex.I := by
    push_cast
    field_simp [hpi] <;> ring

  rw [hexp, Complex.exp_mul_I,
    ← Complex.ofReal_cos,
    ← Complex.ofReal_sin] <;> ring


/-- Identification of the three low Fourier modes
    for a real periodic function with zero mean. -/
theorem circle_first_harmonic
    (f : ℝ → ℝ) (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi))
    (hmean : realCosIntegral f 0 = 0)
    (x : ℝ) :
    fourierCoeff (periodicCircle f hf hp) 0 •
        fourier 0 (x : AddCircle (2 * Real.pi)) +
    fourierCoeff (periodicCircle f hf hp) 1 •
        fourier 1 (x : AddCircle (2 * Real.pi)) +
    fourierCoeff (periodicCircle f hf hp) (-1) •
        fourier (-1) (x : AddCircle (2 * Real.pi)) =
    (((realCosIntegral f 1 * Real.cos x +
       realSinIntegral f 1 * Real.sin x) /
        Real.pi : ℝ) : ℂ) := by

  have hs0 : realSinIntegral f 0 = 0 := by
    simp [realSinIntegral]

  have hcNeg :
      realCosIntegral f (-1) =
        realCosIntegral f 1 := by
    simp [realCosIntegral, neg_mul]

  have hsNeg :
      realSinIntegral f (-1) =
        -realSinIntegral f 1 := by
    simp [realSinIntegral, neg_mul,
      intervalIntegral.integral_neg]

  rw [circle_coeff_formula f hf hp 0,
    circle_coeff_formula f hf hp 1,
    circle_coeff_formula f hf hp (-1)]

  rw [hmean, hs0, hcNeg, hsNeg]

  rw [fourier_zero,
    fourier_eval_two_pi 1 x,
    fourier_eval_two_pi (-1) x]

  apply Complex.ext <;>
    simp [Complex.real_smul, smul_eq_mul,
      Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im] <;>
    field_simp [Real.pi_ne_zero] <;> ring


/-- Pointwise remainder estimate in real variables.
    The stationary first harmonic is removed. -/
theorem real_first_harmonic_remainder
    (k : ℝ → ℝ → ℝ)
    (t : ℝ)
    (hf : Continuous (k t))
    (hp : Function.Periodic (k t) (2 * Real.pi))
    (hmean : realCosIntegral (k t) 0 = 0)
    (g : ℕ → ℝ) (S : ℝ)
    (hg : HasSum g S)
    (hbound : ∀ m : ℕ,
      (1 / (2 * Real.pi)) *
        (|rawFourierCoeff k (m+2) 0 t| +
         |rawFourierCoeff k (m+2)
           (-Real.pi/2) t|) ≤ g m)
    (x : ℝ) :
    |k t x -
      (realCosIntegral (k t) 1 * Real.cos x +
       realSinIntegral (k t) 1 * Real.sin x) /
        Real.pi| ≤ 2*S := by

  have hpos (m : ℕ) :
      ‖fourierCoeff
        (periodicCircle (k t) hf hp)
        ((m : ℤ)+2)‖ ≤ g m := by
    have h :=
      (circle_raw_coeff_bounds
        k t hf hp (m+2)).1
    have hh := le_trans h (hbound m)
    simpa only [Nat.cast_add, Nat.cast_ofNat]
      using hh

  have hneg (m : ℕ) :
      ‖fourierCoeff
        (periodicCircle (k t) hf hp)
        (-((m : ℤ)+2))‖ ≤ g m := by
    have h :=
      (circle_raw_coeff_bounds
        k t hf hp (m+2)).2
    have hh := le_trans h (hbound m)
    simpa only [Nat.cast_add, Nat.cast_ofNat]
      using hh

  have h :=
    circle_remainder_bound
      (periodicCircle (k t) hf hp)
      g S hg hpos hneg
      (x : AddCircle (2 * Real.pi))

  rw [periodicCircle_coe,
    circle_first_harmonic (k t) hf hp hmean x,
    ← Complex.ofReal_sub,
    Complex.norm_real,
    Real.norm_eq_abs] at h

  exact h


#print axioms fourier_eval_two_pi
#print axioms circle_first_harmonic
#print axioms real_first_harmonic_remainder

end PlanarC43

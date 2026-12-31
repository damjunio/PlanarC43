import PlanarC43.FourierReconstruction

noncomputable section
open MeasureTheory Set AddCircle ContinuousMap
open scoped Interval

namespace PlanarC43

local instance : Fact (0 < (2 * Real.pi : ℝ)) :=
  ⟨by positivity⟩

/-- Real periodic functions as complex-valued
    continuous functions on the additive circle. -/
def periodicCircle
    (f : ℝ → ℝ) (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) :
    C(AddCircle (2 * Real.pi), ℂ) where
  toFun :=
    AddCircle.liftIoc (2 * Real.pi) 0
      (fun x => (f x : ℂ))
  continuous_toFun := by
    apply AddCircle.liftIoc_zero_continuous
    · have h : f 0 = f (2 * Real.pi) := by
        simpa only [zero_add] using (hp 0).symm
      exact congrArg (fun r : ℝ => (r : ℂ)) h
    · exact
        (Complex.continuous_ofReal.comp hf).continuousOn


/-- The circle representation agrees with the
    original function on the fundamental interval. -/
theorem periodicCircle_coe_Ioc
    (f : ℝ → ℝ) (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi))
    (x : ℝ)
    (hx : x ∈ Set.Ioc 0 (2 * Real.pi)) :
    periodicCircle f hf hp
      (x : AddCircle (2 * Real.pi)) =
        (f x : ℂ) := by
  change AddCircle.liftIoc (2 * Real.pi) 0
    (fun y => (f y : ℂ)) _ = _
  exact AddCircle.liftIoc_zero_coe_apply hx


/-- Agreement with the original function at
    every real argument, by periodicity. -/
theorem periodicCircle_coe
    (f : ℝ → ℝ) (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi))
    (x : ℝ) :
    periodicCircle f hf hp
      (x : AddCircle (2 * Real.pi)) =
        (f x : ℂ) := by

  let h : Function.Periodic
      (fun y : ℝ => (f y : ℂ))
      (2 * Real.pi) :=
    fun y => congrArg
      (fun r : ℝ => (r : ℂ)) (hp y)

  have he :
      ⇑(periodicCircle f hf hp) = h.lift := by
    funext z

    have himage :
        ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
          Set.Ioc 0 (2 * Real.pi) = Set.univ := by
      simpa only [zero_add] using
        AddCircle.coe_image_Ioc_eq
          (2 * Real.pi) (0 : ℝ)

    have hz :
        z ∈ ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
          Set.Ioc 0 (2 * Real.pi) := by
      rw [himage]
      exact Set.mem_univ z

    obtain ⟨y, hy, rfl⟩ := hz

    rw [periodicCircle_coe_Ioc f hf hp y hy]
    exact (h.lift_coe y).symm

  rw [he]
  exact h.lift_coe x


/-- Unnormalized cosine coefficient. -/
def realCosIntegral
    (f : ℝ → ℝ) (n : ℤ) : ℝ :=
  ∫ x in 0..(2 * Real.pi),
    Real.cos ((n : ℝ) * x) * f x


/-- Unnormalized sine coefficient. -/
def realSinIntegral
    (f : ℝ → ℝ) (n : ℤ) : ℝ :=
  ∫ x in 0..(2 * Real.pi),
    Real.sin ((n : ℝ) * x) * f x


/-- Exact correspondence between the real
    coefficients and Mathlib's complex
    Fourier coefficients. -/
theorem circle_coeff_formula
    (f : ℝ → ℝ) (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi))
    (n : ℤ) :
    fourierCoeff (periodicCircle f hf hp) n =
      (1 / (2 * Real.pi) : ℝ) •
        ((realCosIntegral f n : ℂ) -
          (realSinIntegral f n : ℂ) *
            Complex.I) := by

  have hA :
      Continuous (fun x : ℝ =>
        ((Real.cos ((n : ℝ)*x) * f x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).mul hf)

  have hB :
      Continuous (fun x : ℝ =>
        ((Real.sin ((n : ℝ)*x) * f x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).mul hf)

  have hpoint (x : ℝ) :
      fourier (-n)
        (x : AddCircle (2 * Real.pi)) •
        periodicCircle f hf hp
          (x : AddCircle (2 * Real.pi)) =
      ((Real.cos ((n : ℝ)*x) * f x : ℝ) : ℂ) -
        ((Real.sin ((n : ℝ)*x) * f x : ℝ) : ℂ) *
          Complex.I := by

    rw [fourier_coe_apply,
      periodicCircle_coe, smul_eq_mul]

    have hpi : (Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

    have hexp :
        (2 : ℂ) * (Real.pi : ℂ) *
          Complex.I * ((-n : ℤ) : ℂ) *
          (x : ℂ) /
          ((2 * Real.pi : ℝ) : ℂ) =
        ((-((n : ℝ)*x) : ℝ) : ℂ) *
          Complex.I := by
      push_cast
      field_simp [hpi] <;> ring

    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring

  rw [fourierCoeff_eq_intervalIntegral _ _ 0,
    zero_add]

  simp_rw [hpoint]

  simp only [
    intervalIntegral.integral_sub
      (hA.intervalIntegrable 0 (2 * Real.pi))
      ((hB.mul continuous_const).intervalIntegrable
        0 (2 * Real.pi)),
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal,
    realCosIntegral,
    realSinIntegral]


/-- Complex coefficients are controlled by
    the corresponding real coefficients. -/
theorem circle_coeff_norm_bound
    (f : ℝ → ℝ) (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi))
    (n : ℤ) :
    ‖fourierCoeff (periodicCircle f hf hp) n‖ ≤
      (1 / (2 * Real.pi)) *
        (|realCosIntegral f n| +
          |realSinIntegral f n|) := by

  rw [circle_coeff_formula, norm_smul,
    Real.norm_eq_abs,
    abs_of_nonneg
      (show 0 ≤ 1 / (2 * Real.pi) by positivity)]

  apply mul_le_mul_of_nonneg_left _ (by positivity)

  calc
    _ ≤ ‖(realCosIntegral f n : ℂ)‖ +
        ‖(realSinIntegral f n : ℂ) *
          Complex.I‖ :=
      norm_sub_le _ _
    _ = _ := by
      rw [norm_mul, Complex.norm_I, mul_one]
      simp [Complex.norm_real, Real.norm_eq_abs]


#print axioms periodicCircle_coe_Ioc
#print axioms periodicCircle_coe
#print axioms circle_coeff_formula
#print axioms circle_coeff_norm_bound

end PlanarC43

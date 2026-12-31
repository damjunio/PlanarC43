import PlanarC43.CubicLipschitz

noncomputable section
open Filter Set
open scoped Topology

namespace PlanarC43

/-- The derivative of |s|^(4/3), expressed
    using positive and negative parts. -/
def aronssonSlope (s : ℝ) : ℝ :=
  fourThirds *
    ((max s 0)^third -
      (max (-s) 0)^third)


/-- Formula on the nonnegative half-line. -/
theorem aronssonSlope_of_nonneg
    (s : ℝ) (hs : 0 ≤ s) :
    aronssonSlope s =
      fourThirds * s^third := by

  simp only [aronssonSlope,
    max_eq_left hs,
    max_eq_right (neg_nonpos.mpr hs),
    Real.zero_rpow
      (show third ≠ 0 by norm_num [third]),
    sub_zero]


/-- Formula on the nonpositive half-line. -/
theorem aronssonSlope_of_nonpos
    (s : ℝ) (hs : s ≤ 0) :
    aronssonSlope s =
      -(fourThirds * (-s)^third) := by

  simp only [aronssonSlope,
    max_eq_right hs,
    max_eq_left (neg_nonneg.mpr hs),
    Real.zero_rpow
      (show third ≠ 0 by norm_num [third]),
    zero_sub, mul_neg]


/-- Continuity of the signed cube-root slope,
    including at the origin. -/
theorem aronssonSlope_continuous :
    Continuous aronssonSlope := by

  have hp :
      Continuous (fun s : ℝ =>
        (max s 0)^third) := by
    apply (continuous_id.max
      continuous_const).rpow_const
    intro s
    exact Or.inr (by norm_num [third])

  have hn :
      Continuous (fun s : ℝ =>
        (max (-s) 0)^third) := by
    apply (continuous_id.neg.max
      continuous_const).rpow_const
    intro s
    exact Or.inr (by norm_num [third])

  unfold aronssonSlope
  exact continuous_const.mul (hp.sub hn)


/-- Differentiation away from the origin. -/
theorem aronsson_scalar_hasDerivAt_ne
    (s : ℝ) (hs : s ≠ 0) :
    HasDerivAt
      (fun x : ℝ => |x|^fourThirds)
      (aronssonSlope s) s := by

  have hexp :
      fourThirds - 1 = third := by
    norm_num [fourThirds, third]

  rcases lt_or_gt_of_ne hs with hn | hp

  · -- Negative half-line.

    rw [aronssonSlope_of_nonpos s hn.le]

    have h :
        HasDerivAt
          (fun x : ℝ => x^fourThirds)
          (fourThirds * (-s)^third)
          (-s) := by

      rw [← hexp]

      exact Real.hasDerivAt_rpow_const
        (Or.inr (by norm_num [fourThirds]))

    have hd :
        HasDerivAt
          (fun x : ℝ => (-x)^fourThirds)
          (-(fourThirds * (-s)^third)) s := by

      simpa only [Function.comp_def,
        mul_neg, mul_one] using
        h.comp s (hasDerivAt_neg s)

    apply hd.congr_of_eventuallyEq

    filter_upwards [Iio_mem_nhds hn] with x hx
    change |x|^fourThirds = (-x)^fourThirds
    rw [abs_of_neg hx]

  · -- Positive half-line.

    rw [aronssonSlope_of_nonneg s hp.le]

    have h :
        HasDerivAt
          (fun x : ℝ => x^fourThirds)
          (fourThirds * s^third) s := by

      rw [← hexp]

      exact Real.hasDerivAt_rpow_const
        (Or.inr (by norm_num [fourThirds]))

    apply h.congr_of_eventuallyEq

    filter_upwards [Ioi_mem_nhds hp] with x hx
    change |x|^fourThirds = x^fourThirds
    rw [abs_of_pos hx]


/-- Differentiation at every point, including
    the origin. -/
theorem aronsson_scalar_hasDerivAt
    (s : ℝ) :
    HasDerivAt
      (fun x : ℝ => |x|^fourThirds)
      (aronssonSlope s) s := by

  by_cases hs : s = 0

  · subst s

    apply hasDerivAt_of_hasDerivAt_of_ne

    · exact aronsson_scalar_hasDerivAt_ne

    · have hc :
          Continuous
            (fun x : ℝ => |x|^fourThirds) :=
        continuous_abs.rpow_const
          (fun x => Or.inr
            (by norm_num [fourThirds]))

      exact hc.continuousAt

    · exact aronssonSlope_continuous.continuousAt

  · exact aronsson_scalar_hasDerivAt_ne s hs


/-- Scalar cube-root identity. -/
theorem third_power_cube
    (s : ℝ) (hs : 0 ≤ s) :
    (s^third)^3 = s := by

  rw [← Real.rpow_natCast _ 3,
    ← Real.rpow_mul hs]

  have hexp : third * ((3 : ℕ) : ℝ) = 1 := by
    norm_num [third]

  rw [hexp, Real.rpow_one]


/-- Exact scalar inverse identity. -/
theorem aronssonSlope_cube
    (s : ℝ) :
    (27/64 : ℝ)*(aronssonSlope s)^3 = s := by

  by_cases hs : 0 ≤ s

  · rw [aronssonSlope_of_nonneg s hs,
      mul_pow, third_power_cube s hs]

    norm_num [fourThirds] <;> ring

  · have hn : s ≤ 0 := by linarith

    rw [aronssonSlope_of_nonpos s hn]

    calc
      _ = -(27/64 : ℝ) *
          (fourThirds * (-s)^third)^3 := by
        ring

      _ = -(27/64 : ℝ) *
          (fourThirds^3 * (-s)) := by

        rw [mul_pow,
          third_power_cube (-s)
            (neg_nonneg.mpr hn)]

      _ = s := by
        norm_num [fourThirds] <;> ring


/-- Explicit gradient of the Aronsson model. -/
def aronssonGradient (x : Plane) : Plane :=
  EuclideanSpace.single 0 (aronssonSlope (x 0)) -
    EuclideanSpace.single 1 (aronssonSlope (x 1))


/-- The explicit vector is the genuine
    gradient of the Aronsson function. -/
theorem aronsson_hasGradientAt
    (x : Plane) :
    HasGradientAt Aronsson
      (aronssonGradient x) x := by

  let P₀ : Plane →L[ℝ] ℝ :=
    EuclideanSpace.proj 0

  let P₁ : Plane →L[ℝ] ℝ :=
    EuclideanSpace.proj 1

  have h₀ :
      HasFDerivAt
        (fun y : Plane => |y 0|^fourThirds)
        (aronssonSlope (x 0) • P₀) x := by

    exact
      (aronsson_scalar_hasDerivAt
        (x 0)).comp_hasFDerivAt
          x P₀.hasFDerivAt

  have h₁ :
      HasFDerivAt
        (fun y : Plane => |y 1|^fourThirds)
        (aronssonSlope (x 1) • P₁) x := by

    exact
      (aronsson_scalar_hasDerivAt
        (x 1)).comp_hasFDerivAt
          x P₁.hasFDerivAt

  have hF :
      HasFDerivAt Aronsson
        (aronssonSlope (x 0) • P₀ -
          aronssonSlope (x 1) • P₁) x :=
    h₀.sub h₁

  have hL :
      (InnerProductSpace.toDual ℝ Plane)
        (aronssonGradient x) =
      aronssonSlope (x 0) • P₀ -
        aronssonSlope (x 1) • P₁ := by

    apply ContinuousLinearMap.ext
    intro y

    rw [InnerProductSpace.toDual_apply,
      aronssonGradient,
      inner_sub_left,
      EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left]

    simp [P₀, P₁, smul_eq_mul]

  apply hasGradientAt_iff_hasFDerivAt.mpr
  rw [hL]
  exact hF


/-- Identification with the gradient used
    throughout the project. -/
theorem aronsson_gradient_eq
    (x : Plane) :
    grad Aronsson x = aronssonGradient x := by

  exact (aronsson_hasGradientAt x).gradient


theorem aronsson_gradient_coord_zero
    (x : Plane) :
    (grad Aronsson x) 0 =
      aronssonSlope (x 0) := by

  rw [aronsson_gradient_eq]

  simp [aronssonGradient,
    EuclideanSpace.single_apply]


theorem aronsson_gradient_coord_one
    (x : Plane) :
    (grad Aronsson x) 1 =
      -aronssonSlope (x 1) := by

  rw [aronsson_gradient_eq]

  simp [aronssonGradient,
    EuclideanSpace.single_apply]


/-- The cubic inverse is the left inverse of
    the genuine Aronsson gradient, everywhere. -/
theorem cubicInverse_aronsson_gradient
    (x : Plane) :
    cubicInverse (grad Aronsson x) = x := by

  apply PiLp.ext
  intro i
  fin_cases i

  · change
      (27/64 : ℝ) *
        ((grad Aronsson x) 0)^3 = x 0

    rw [aronsson_gradient_coord_zero]
    exact aronssonSlope_cube (x 0)

  · change
      -(27/64 : ℝ) *
        ((grad Aronsson x) 1)^3 = x 1

    rw [aronsson_gradient_coord_one]

    calc
      _ = (27/64 : ℝ) *
          (aronssonSlope (x 1))^3 := by
        ring
      _ = x 1 :=
        aronssonSlope_cube (x 1)


/-- Initial inverse comparison directly from
    closeness to the Aronsson gradient. -/
theorem aronsson_initial_comparison
    (x p : Plane)
    (ε : ℝ)
    (hε : 0 ≤ ε)
    (hsmall : ε ≤ 1)
    (hp : ‖p‖ ≤ 1)
    (hclose :
      ‖grad Aronsson x-p‖ ≤ ε) :
    ‖x-cubicInverse p‖ ≤
      (81/16 : ℝ)*ε := by

  exact initial_inverse_comparison
    x p (grad Aronsson x)
    ε hε hsmall hp hclose
    (cubicInverse_aronsson_gradient x)


#print axioms aronssonSlope_continuous
#print axioms aronsson_scalar_hasDerivAt
#print axioms third_power_cube
#print axioms aronssonSlope_cube
#print axioms aronsson_hasGradientAt
#print axioms aronsson_gradient_eq
#print axioms cubicInverse_aronsson_gradient
#print axioms aronsson_initial_comparison

end PlanarC43

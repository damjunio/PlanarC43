import PlanarC43.SupportCenter

noncomputable section
namespace PlanarC43

/-- The explicit support function of
    the Aronsson inverse gradient map. -/
def aronssonSupport (t θ : ℝ) : ℝ :=
  (27/128 : ℝ) * Real.exp (-3*t) *
    Real.sin (2*θ)


/-- The reference support function is C²
    jointly in time and angle. -/
theorem aronsson_support_smooth :
    ContDiff ℝ 2
      (fun z : ℝ × ℝ =>
        aronssonSupport z.1 z.2) := by
  unfold aronssonSupport
  fun_prop


/-- The reference support function
    is periodic in the angular variable. -/
theorem aronsson_support_periodic
    (t θ : ℝ) :
    aronssonSupport t (θ+2*Real.pi) =
      aronssonSupport t θ := by
  unfold aronssonSupport
  rw [show 2*(θ+2*Real.pi) =
    2*θ+2*Real.pi+2*Real.pi by ring,
    Real.sin_add_two_pi,
    Real.sin_add_two_pi]


/-- First angular derivative. -/
theorem aronsson_support_angle_deriv
    (t θ : ℝ) :
    deriv (aronssonSupport t) θ =
      (27/64 : ℝ) * Real.exp (-3*t) *
        Real.cos (2*θ) := by

  have hlin :
      HasDerivAt
        (fun x : ℝ => 2*x) 2 θ := by
    simpa only [mul_one] using
      (hasDerivAt_id' θ).const_mul (2 : ℝ)

  have hs :=
    (Real.hasDerivAt_sin (2*θ)).comp θ hlin

  have h :
      HasDerivAt (aronssonSupport t)
        ((27/64 : ℝ)*Real.exp (-3*t)*
          Real.cos (2*θ)) θ := by

    unfold aronssonSupport
    convert
      hs.const_mul
        ((27/128 : ℝ)*Real.exp (-3*t))
      using 1 <;> ring

  exact h.deriv


/-- Second angular derivative. -/
theorem aronsson_support_angle_deriv2
    (t θ : ℝ) :
    deriv (deriv (aronssonSupport t)) θ =
      -4 * aronssonSupport t θ := by

  have heq :
      deriv (aronssonSupport t) =
        fun x : ℝ =>
          (27/64 : ℝ)*Real.exp (-3*t)*
            Real.cos (2*x) :=
    funext (aronsson_support_angle_deriv t)

  rw [heq]

  have hlin :
      HasDerivAt
        (fun x : ℝ => 2*x) 2 θ := by
    simpa only [mul_one] using
      (hasDerivAt_id' θ).const_mul (2 : ℝ)

  have hc :=
    (Real.hasDerivAt_cos (2*θ)).comp θ hlin

  have h := hc.const_mul
    ((27/64 : ℝ)*Real.exp (-3*t))

  have hd :
      deriv (fun x : ℝ =>
        (27/64 : ℝ)*Real.exp (-3*t)*
          Real.cos (2*x)) θ =
      (27/64 : ℝ)*Real.exp (-3*t)*
        (-Real.sin (2*θ)*2) := by
    simpa only [Function.comp_def] using h.deriv

  rw [hd]
  unfold aronssonSupport
  ring


/-- Time derivative of the model. -/
theorem aronsson_support_time_deriv
    (t θ : ℝ) :
    deriv (fun s => aronssonSupport s θ) t =
      -3 * aronssonSupport t θ := by

  have hlin :
      HasDerivAt
        (fun s : ℝ => -3*s) (-3) t := by
    simpa only [mul_one] using
      (hasDerivAt_id' t).const_mul (-3 : ℝ)

  have h :=
    (hlin.exp.const_mul (27/128 : ℝ)).mul_const
      (Real.sin (2*θ))

  unfold aronssonSupport
  rw [h.deriv]
  ring


/-- The Aronsson support function solves
    h_t = h_θθ + h. -/
theorem aronsson_support_heat :
    HeatEquation aronssonSupport := by

  intro t θ ht

  rw [aronsson_support_time_deriv,
    aronsson_support_angle_deriv2]

  ring


/-- Exponential homogeneity in logarithmic time. -/
theorem model_exp_cube (t : ℝ) :
    Real.exp (-3*t) =
      (Real.exp (-t))^3 := by
  rw [show -3*t = -t + -t + -t by ring,
    Real.exp_add, Real.exp_add]
  ring


/-- Exact reconstruction of the cubic inverse
    from the reference support function. -/
theorem aronsson_support_reconstruction
    (t θ : ℝ) :
    cubicInverse (Real.exp (-t) • tau θ) =
      aronssonSupport t θ • nu θ +
        deriv (aronssonSupport t) θ • tau θ := by

  rw [cubicInverse_smul,
    aronsson_support_angle_deriv]

  apply PiLp.ext
  intro i
  fin_cases i

  · change
      (Real.exp (-t))^3 *
        ((27/64 : ℝ)*Real.cos θ^3) =
      aronssonSupport t θ * Real.sin θ +
        ((27/64 : ℝ)*Real.exp (-3*t)*
          Real.cos (2*θ))*Real.cos θ

    unfold aronssonSupport

    rw [Real.sin_two_mul,
      Real.cos_two_mul', model_exp_cube]

    ring

  · change
      (Real.exp (-t))^3 *
        (-(27/64 : ℝ)*Real.sin θ^3) =
      aronssonSupport t θ * (-Real.cos θ) +
        ((27/64 : ℝ)*Real.exp (-3*t)*
          Real.cos (2*θ))*Real.sin θ

    unfold aronssonSupport

    rw [Real.sin_two_mul,
      Real.cos_two_mul', model_exp_cube]

    ring


/-- Uniform boundedness of the reference
    support function for nonnegative times. -/
theorem aronsson_support_abs_le
    (t θ : ℝ) (ht : 0 ≤ t) :
    |aronssonSupport t θ| ≤ (27/128 : ℝ) := by

  have he : Real.exp (-3*t) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)

  unfold aronssonSupport

  rw [abs_mul, abs_mul,
    abs_of_nonneg
      (show 0 ≤ (27/128 : ℝ) by norm_num),
    abs_of_pos (Real.exp_pos _)]

  calc
    _ ≤ (27/128 : ℝ)*Real.exp (-3*t)*1 :=
      mul_le_mul_of_nonneg_left
        (Real.abs_sin_le_one _)
        (by positivity)

    _ ≤ 27/128 := by
      rw [mul_one]
      nlinarith only [he]


#print axioms aronsson_support_smooth
#print axioms aronsson_support_periodic
#print axioms aronsson_support_angle_deriv
#print axioms aronsson_support_angle_deriv2
#print axioms aronsson_support_time_deriv
#print axioms aronsson_support_heat
#print axioms aronsson_support_reconstruction
#print axioms aronsson_support_abs_le

end PlanarC43

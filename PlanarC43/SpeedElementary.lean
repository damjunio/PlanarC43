import PlanarC43.CriticalProfileNormalization

noncomputable section

namespace PlanarC43

/-- An elementary logarithmic estimate for
    the difference of squared positive speeds. -/
theorem speed_square_log_ordered
    (a b : ℝ)
    (hb : 0 < b)
    (hba : b ≤ a) :
    |a^2 - b^2| ≤
      2 * a^2 * |Real.log a - Real.log b| := by

  have ha : 0 < a :=
    lt_of_lt_of_le hb hba

  have hlog :=
    Real.log_le_sub_one_of_pos
      (div_pos hb ha)

  rw [Real.log_div hb.ne' ha.ne'] at hlog

  have hdiv :
      a * (b / a - 1) = b - a := by

    field_simp [ha.ne'] <;> ring

  have hmul :=
    mul_le_mul_of_nonneg_left hlog ha.le

  rw [hdiv] at hmul

  have hdiff :
      a - b ≤ a * (Real.log a - Real.log b) := by

    linarith

  have hlognonneg :
      0 ≤ Real.log a - Real.log b :=
    sub_nonneg.mpr (Real.log_le_log hb hba)

  have hsq :
      0 ≤ a^2 - b^2 := by

    nlinarith [
      mul_nonneg
        (sub_nonneg.mpr hba)
        (add_nonneg ha.le hb.le)]

  calc
    |a^2 - b^2| = (a - b) * (a + b) := by

      rw [abs_of_nonneg hsq]
      ring

    _ ≤ (a - b) * (2 * a) :=

      mul_le_mul_of_nonneg_left
        (by linarith) (sub_nonneg.mpr hba)

    _ ≤ (a * (Real.log a - Real.log b)) *
        (2 * a) :=

      mul_le_mul_of_nonneg_right hdiff
        (by positivity)

    _ = 2 * a^2 * |Real.log a - Real.log b| := by

      rw [abs_of_nonneg hlognonneg]
      ring


/-- The logarithmic gradient difference
    is invariant under positive amplitude scaling. -/
theorem speed_log_scale_cancel
    (a b L : ℝ)
    (ha : 0 < a)
    (hb : 0 < b)
    (hL : 0 < L) :
    Real.log (a / L) - Real.log (b / L) =
      Real.log a - Real.log b := by

  rw [Real.log_div ha.ne' hL.ne',
      Real.log_div hb.ne' hL.ne']

  ring


/-- The rational power identity underlying
    the gain of regularity for the squared speed. -/
theorem speed_cube_twoThirds
    (s : ℝ) (hs : 0 ≤ s) :
    (s^3)^twoThirds = s^2 := by

  calc
    (s^3)^twoThirds =
        (s ^ (3 : ℝ)) ^ twoThirds := by

      norm_num

    _ = s ^ (3 * twoThirds) :=

      (Real.rpow_mul hs _ _).symm

    _ = s^2 := by

      have h :
          (3 : ℝ) * twoThirds = (2 : ℝ) := by

        norm_num [twoThirds]

      rw [h]

      norm_num


/-- Intrinsic scaling cancellation:
    a² * (s / r)^(2/3) = K² * s^(2/3)
    for r = (a / K)^3. -/
theorem speed_intrinsic_power_cancel
    (a K s : ℝ)
    (ha : 0 < a)
    (hK : 0 < K)
    (hs : 0 ≤ s) :
    a^2 * (s / (a / K)^3)^twoThirds =
      K^2 * s^twoThirds := by

  have hq : 0 ≤ a / K :=
    div_nonneg ha.le hK.le

  rw [Real.div_rpow hs (pow_nonneg hq 3),
      speed_cube_twoThirds _ hq]

  field_simp [ha.ne', hK.ne'] <;> ring


/-- The distant-pair estimate needs neither
    logarithmic regularity nor the PDE. -/
theorem speed_distant_pair
    (a b K s : ℝ)
    (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hba : b ≤ a)
    (hK : 0 < K)
    (hfar : (a / K)^3 ≤ s) :
    |a^2 - b^2| ≤ K^2 * s^twoThirds := by

  have hq : 0 ≤ a / K :=
    div_nonneg ha hK.le

  have hpow :=
    Real.rpow_le_rpow
      (pow_nonneg hq 3) hfar
      (show 0 ≤ twoThirds by
        norm_num [twoThirds])

  rw [speed_cube_twoThirds _ hq] at hpow

  have hscaled :=
    mul_le_mul_of_nonneg_left hpow
      (sq_nonneg K)

  have hcancel :
      K^2 * (a / K)^2 = a^2 := by

    field_simp [hK.ne'] <;> ring

  rw [hcancel] at hscaled

  have hsq : 0 ≤ a^2 - b^2 := by

    nlinarith [
      mul_nonneg
        (sub_nonneg.mpr hba)
        (add_nonneg ha hb)]

  calc
    |a^2 - b^2| = a^2 - b^2 :=
      abs_of_nonneg hsq

    _ ≤ a^2 := by
      nlinarith [sq_nonneg b]

    _ ≤ K^2 * s^twoThirds :=
      hscaled


/-- The nearby-pair estimate following from
    logarithmic regularity at the intrinsic scale. -/
theorem speed_nearby_pair
    (a b K s C : ℝ)
    (hb : 0 < b)
    (hba : b ≤ a)
    (hK : 0 < K)
    (hs : 0 ≤ s)
    (hlog :
      |Real.log (a / a) - Real.log (b / a)| ≤
        C * (s / (a / K)^3)^twoThirds) :
    |a^2 - b^2| ≤
      2 * C * K^2 * s^twoThirds := by

  have ha : 0 < a :=
    lt_of_lt_of_le hb hba

  rw [speed_log_scale_cancel a b a ha hb ha]
    at hlog

  calc
    |a^2 - b^2| ≤
        2 * a^2 * |Real.log a - Real.log b| :=
      speed_square_log_ordered a b hb hba

    _ ≤ 2 * a^2 *
        (C * (s / (a / K)^3)^twoThirds) :=

      mul_le_mul_of_nonneg_left hlog
        (by positivity)

    _ = 2 * C *
        (a^2 * (s / (a / K)^3)^twoThirds) := by

      ring

    _ = 2 * C * K^2 * s^twoThirds := by

      rw [speed_intrinsic_power_cancel a K s ha hK hs]
      ring


#print axioms speed_square_log_ordered
#print axioms speed_log_scale_cancel
#print axioms speed_cube_twoThirds
#print axioms speed_intrinsic_power_cancel
#print axioms speed_distant_pair
#print axioms speed_nearby_pair

-- Inspect the ingredients for the PDE step.
#print speedSquared
#print Normalized
#print scaledField
#print affinePoint
#print orthogonalField

#check affine_remainder_of_holder
#check uniform_affine_flatness
#check exists_gradient_alignment
#check aligned_linear_part
#check square_four_subset_ball
#check unit_ball_subset_square
#check scaledField_gradient
#check scaledField_infinityHarmonic
#check scaledField_oscLE
#check orthogonal_gradient
#check orthogonal_infinityHarmonic_ball

end PlanarC43

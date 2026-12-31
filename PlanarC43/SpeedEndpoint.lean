import PlanarC43.SpeedLocalEstimate

noncomputable section

open Set

namespace PlanarC43

/-- Decomposition of the dimensional exponent. -/
theorem speed_rpow_eightThirds
    (R : ℝ) (hR : 0 < R) :
    R ^ (8 / 3 : ℝ) =
      R^2 * R^twoThirds := by

  have h :
      (8 / 3 : ℝ) = 2 + twoThirds := by

    norm_num [twoThirds]

  rw [h, Real.rpow_add hR]

  norm_num


/-- Physical distant-pair estimate. -/
theorem speed_physical_far_bound
    (R M H s G : ℝ)
    (hR : 0 < R)
    (hs : 0 ≤ s)
    (hscale : R^2 * G ≤ H^2 * M^2)
    (hfar : R / 4 ≤ s) :
    R ^ (8 / 3 : ℝ) * G ≤
      (H^2 * (4 : ℝ)^twoThirds) *
        M^2 * s^twoThirds := by

  have hRs : R ≤ 4 * s := by
    linarith

  have hp :=
    Real.rpow_le_rpow hR.le hRs
      (show 0 ≤ twoThirds by
        norm_num [twoThirds])

  rw [Real.mul_rpow
        (by norm_num : 0 ≤ (4 : ℝ)) hs]
    at hp

  calc
    R ^ (8 / 3 : ℝ) * G =
        (R^2 * G) * R^twoThirds := by

      rw [speed_rpow_eightThirds R hR]

      ring

    _ ≤ (H^2 * M^2) * R^twoThirds :=

      mul_le_mul_of_nonneg_right hscale
        (Real.rpow_nonneg hR.le _)

    _ ≤ (H^2 * M^2) *
        ((4 : ℝ)^twoThirds * s^twoThirds) :=

      mul_le_mul_of_nonneg_left hp
        (by positivity)

    _ = (H^2 * (4 : ℝ)^twoThirds) *
        M^2 * s^twoThirds := by

      ring


/-- Physical rescaling of the centered
    squared-gradient estimate. -/
theorem speed_physical_close_bound
    (R M s G L : ℝ)
    (hR : 0 < R)
    (hM : 0 < M)
    (hs : 0 ≤ s)
    (hlocal :
      ((R / 2) / M)^2 * G ≤
        L * (s / (R / 2))^twoThirds) :
    R ^ (8 / 3 : ℝ) * G ≤
      (4 * (2 : ℝ)^twoThirds * L) *
        M^2 * s^twoThirds := by

  let r : ℝ := R / 2

  have hr : 0 < r := by

    dsimp [r]
    positivity

  have hlocal' :
      (r / M)^2 * G ≤
        L * (s / r)^twoThirds :=
    hlocal

  have hmul :=
    mul_le_mul_of_nonneg_left hlocal'
      (show 0 ≤ M^2 * r^twoThirds by
        positivity)

  have hleft :
      M^2 * r^twoThirds *
        ((r / M)^2 * G) =
          r^2 * r^twoThirds * G := by

    field_simp [hM.ne'] <;> ring

  have hpow :
      0 < r^twoThirds :=
    Real.rpow_pos_of_pos hr _

  have hright :
      M^2 * r^twoThirds *
        (L * (s / r)^twoThirds) =
          L * M^2 * s^twoThirds := by

    rw [Real.div_rpow hs hr.le]

    field_simp [hpow.ne'] <;> ring

  rw [hleft, hright] at hmul

  have hRtwo : R^2 = 4 * r^2 := by

    dsimp [r]

    ring

  have hRe : R = 2 * r := by

    dsimp [r]

    ring

  have hRpow :
      R^twoThirds =
        (2 : ℝ)^twoThirds * r^twoThirds := by

    calc
      R^twoThirds = (2 * r)^twoThirds :=

        congrArg (fun t : ℝ => t^twoThirds)
          hRe

      _ = (2 : ℝ)^twoThirds * r^twoThirds :=

        Real.mul_rpow (by norm_num) hr.le

  calc
    R ^ (8 / 3 : ℝ) * G =
        (4 * (2 : ℝ)^twoThirds) *
          (r^2 * r^twoThirds * G) := by

      rw [speed_rpow_eightThirds R hR,
          hRtwo, hRpow]

      ring

    _ ≤ (4 * (2 : ℝ)^twoThirds) *
        (L * M^2 * s^twoThirds) :=

      mul_le_mul_of_nonneg_left hmul
        (by positivity)

    _ = (4 * (2 : ℝ)^twoThirds * L) *
        M^2 * s^twoThirds := by

      ring


/-- The squared-gradient regularity theorem,
    obtained from the main endpoint estimate
    and Xu's flatness theorem. -/
theorem speed_from_endpoint_verified
    (xu : XuFlat)
    (main : MainTheorem) :
    SpeedTheorem := by

  obtain ⟨L, hL, hcenter⟩ :=
    normalized_center_speed_ordered main xu

  obtain ⟨H, hH, hmain⟩ := main

  let Cfar : ℝ :=
    H^2 * (4 : ℝ)^twoThirds

  let Cnear : ℝ :=
    4 * (2 : ℝ)^twoThirds * L

  let C : ℝ := max Cfar Cnear

  have hCfar : 0 < Cfar := by

    dsimp [Cfar]

    positivity

  have hC : 0 < C :=
    lt_of_lt_of_le hCfar
      (le_max_left _ _)

  refine ⟨C, hC, ?_⟩

  intro u a R M hR hM hu hosc x hx y hy

  have hreg :=
    hmain u a R M hR hM hu hosc

  have hd :
      ∀ p ∈ Metric.ball a (R / 2),
        DifferentiableAt ℝ u p := by

    intro p hp

    have hwithin :
        DifferentiableWithinAt ℝ u
          (Metric.ball a (R / 2)) p :=
      hreg.1.differentiableOn
        (by norm_num) p hp

    exact hwithin.differentiableAt
      (Metric.isOpen_ball.mem_nhds hp)


  -- First prove the estimate when the larger
  -- gradient occurs at the first point.

  have hordered :
      ∀ p ∈ Metric.ball a (R / 2),
        ∀ q ∈ Metric.ball a (R / 2),
          ‖grad u q‖ ≤ ‖grad u p‖ →
          R ^ (8 / 3 : ℝ) *
            |speedSquared u p -
              speedSquared u q| ≤
            C * M^2 *
              (dist p q)^twoThirds := by

    intro p hp q hq horder

    let G : ℝ :=
      |speedSquared u p - speedSquared u q|

    have hG : 0 ≤ G :=
      abs_nonneg _

    have hsq :
        0 ≤ ‖grad u p‖^2 -
          ‖grad u q‖^2 := by

      nlinarith [
        mul_nonneg
          (sub_nonneg.mpr horder)
          (add_nonneg
            (norm_nonneg (grad u p))
            (norm_nonneg (grad u q)))]

    have hgrad2 :
        R^2 * G ≤ H^2 * M^2 := by

      have hbound :=
        hreg.2.1 p hp

      have hpow :=
        pow_le_pow_left₀
          (mul_nonneg hR.le
            (norm_nonneg (grad u p)))
          hbound 2

      dsimp [G, speedSquared]

      rw [abs_of_nonneg hsq]

      calc
        R^2 * (‖grad u p‖^2 -
            ‖grad u q‖^2) ≤
            R^2 * ‖grad u p‖^2 :=

          mul_le_mul_of_nonneg_left
            (by nlinarith [
              sq_nonneg ‖grad u q‖])
            (sq_nonneg R)

        _ = (R * ‖grad u p‖)^2 := by
          ring

        _ ≤ (H * M)^2 :=
          hpow

        _ = H^2 * M^2 := by
          ring

    change R ^ (8 / 3 : ℝ) * G ≤
      C * M^2 * (dist p q)^twoThirds


    -- Zero oscillation.

    by_cases hMzero : M = 0

    · have hmult : R^2 * G ≤ 0 := by

        simpa [hMzero] using hgrad2

      have hGle : G ≤ 0 := by

        by_contra! hpos

        have hh :=
          mul_pos
            (by positivity : 0 < R^2) hpos

        linarith

      have hGzero : G = 0 :=
        le_antisymm hGle hG

      simp [hGzero, hMzero]

    have hMpos : 0 < M :=
      lt_of_le_of_ne hM
        (Ne.symm hMzero)


    -- Distant pair.

    by_cases hfar : R / 4 ≤ dist p q

    · calc
        R ^ (8 / 3 : ℝ) * G ≤
            Cfar * M^2 *
              (dist p q)^twoThirds :=

          speed_physical_far_bound
            R M H (dist p q) G
            hR dist_nonneg hgrad2 hfar

        _ ≤ C * M^2 *
              (dist p q)^twoThirds :=

          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (le_max_left _ _)
              (sq_nonneg M))
            (Real.rpow_nonneg dist_nonneg _)


    -- Nearby pair: center the normalization
    -- at the point with the larger gradient.

    have hnear : dist p q < R / 4 :=
      lt_of_not_ge hfar

    let r : ℝ := R / 2

    have hr : 0 < r := by

      dsimp [r]
      positivity

    have hsub :
        Metric.ball p r ⊆ Metric.ball a R := by

      intro z hz

      have hzp : dist z p < r := hz
      have hpa : dist p a < R / 2 := hp

      change dist z a < R

      have htri :=
        dist_triangle z p a

      dsimp [r] at hzp

      linarith

    have huSmall :
        InfinityHarmonic (Metric.ball p r) u :=
      infinityHarmonic_restrict
        (Metric.ball a R) (Metric.ball p r)
        u Metric.isOpen_ball hsub hu

    have hoscSmall :
        OscLE u (Metric.ball p r) M := by

      intro z hz t ht

      exact hosc z (hsub hz) t (hsub ht)

    let w : ScalarField :=
      scaledField p r M⁻¹ 0 u

    have hwh :
        InfinityHarmonic (B 1) w :=
      infinityHarmonic_rescale_ball
        u p r M⁻¹ 0 hr
        (inv_pos.mpr hMpos) huSmall

    have hwo :=
      scaledField_oscLE
        (Metric.ball p r) u p r M⁻¹ 0 M
        (inv_pos.mpr hMpos).le hoscSmall

    rw [affinePoint_preimage_ball p r hr,
        inv_mul_cancel₀ hMpos.ne'] at hwo

    have hw : Normalized w :=
      ⟨hwh, hwo⟩

    let ξ : Plane := r⁻¹ • (q - p)

    have hdist :
        ‖q - p‖ = dist p q := by

      rw [dist_comm p q, dist_eq_norm]

    have hξnorm :
        ‖ξ‖ = dist p q / r := by

      dsimp [ξ]

      rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr),
          hdist, div_eq_mul_inv, mul_comm]

    have hξ : ξ ∈ B (1 / 2) := by

      change dist ξ (0 : Plane) < 1 / 2

      rw [dist_zero_right, hξnorm]

      apply (div_lt_iff₀ hr).mpr

      dsimp [r]

      linarith

    have hmap : affinePoint p r ξ = q := by

      have hsmul : r • ξ = q - p := by

        dsimp [ξ]

        rw [smul_smul,
          mul_inv_cancel₀ hr.ne',
          one_smul]

      rw [affinePoint, hsmul]

      abel


    -- Gradient scaling at the two points.

    have hgp :
        ‖grad w 0‖ =
          (r / M) * ‖grad u p‖ := by

      have hdp :
          DifferentiableAt ℝ u
            (affinePoint p r 0) := by

        simpa [affinePoint] using hd p hp

      change
        ‖grad (scaledField p r M⁻¹ 0 u) 0‖ =
          (r / M) * ‖grad u p‖

      rw [scaledField_gradient
            p r M⁻¹ 0 u 0 hdp,
          norm_smul, Real.norm_eq_abs,
          abs_of_pos
            (mul_pos
              (inv_pos.mpr hMpos) hr)]

      simp only [affinePoint,
        smul_zero, add_zero]

      rw [div_eq_mul_inv]

      ring

    have hgq :
        ‖grad w ξ‖ =
          (r / M) * ‖grad u q‖ := by

      have hdq :
          DifferentiableAt ℝ u
            (affinePoint p r ξ) := by

        rw [hmap]

        exact hd q hq

      change
        ‖grad (scaledField p r M⁻¹ 0 u) ξ‖ =
          (r / M) * ‖grad u q‖

      rw [scaledField_gradient
            p r M⁻¹ 0 u ξ hdq,
          hmap, norm_smul,
          Real.norm_eq_abs,
          abs_of_pos
            (mul_pos
              (inv_pos.mpr hMpos) hr)]

      rw [div_eq_mul_inv]

      ring

    have hworder :
        ‖grad w ξ‖ ≤ ‖grad w 0‖ := by

      rw [hgp, hgq]

      exact mul_le_mul_of_nonneg_left horder
        (div_nonneg hr.le hMpos.le)


    -- Apply the verified centered estimate.

    have hh :=
      hcenter w hw ξ hξ hworder

    change
      |‖grad w 0‖^2 - ‖grad w ξ‖^2| ≤
        L * ‖ξ‖^twoThirds
      at hh

    rw [hgp, hgq, hξnorm] at hh

    have hfactor :
        |((r / M) * ‖grad u p‖)^2 -
          ((r / M) * ‖grad u q‖)^2| =
          (r / M)^2 * G := by

      have heq :
          ((r / M) * ‖grad u p‖)^2 -
            ((r / M) * ‖grad u q‖)^2 =
          (r / M)^2 *
            (‖grad u p‖^2 -
              ‖grad u q‖^2) := by

        ring

      rw [heq, abs_mul,
        abs_of_nonneg (sq_nonneg _)]

      rfl

    rw [hfactor] at hh

    calc
      R ^ (8 / 3 : ℝ) * G ≤
          Cnear * M^2 *
            (dist p q)^twoThirds :=

        speed_physical_close_bound
          R M (dist p q) G L
          hR hMpos dist_nonneg hh

      _ ≤ C * M^2 *
            (dist p q)^twoThirds :=

        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (le_max_right _ _)
            (sq_nonneg M))
          (Real.rpow_nonneg dist_nonneg _)


  -- Symmetry removes the gradient ordering
  -- assumption and covers arbitrary pairs.

  by_cases horder :
      ‖grad u y‖ ≤ ‖grad u x‖

  · exact hordered x hx y hy horder

  · have hh :=
      hordered y hy x hx
        (le_of_lt (lt_of_not_ge horder))

    simpa only [
      abs_sub_comm
        (speedSquared u y) (speedSquared u x),
      dist_comm y x] using hh


/-- The original speed proof obligation
    is now discharged. -/
theorem speed_obligation_verified :
    SpeedFromEndpoint := by

  exact speed_from_endpoint_verified


/-- Complete conditional formalization of the
    two principal regularity results.

    The literature dependencies are explicit
    theorem arguments. No axioms are introduced. -/
theorem paper_from_all_literature_inputs
    (D : PlanarDegreeTheory)
    (es : EvansSavin)
    (xu : XuFlat)
    (xuFinite : XuFiniteCriticalInput)
    (xuIndex : XuLocalIndexInput D)
    (xuCylinder : XuFourEdgeCylinderInput D)
    (xuAsymptotic : XuCriticalAsymptoticInput) :
    MainTheorem ∧ SpeedTheorem := by

  have hmain : MainTheorem :=
    main_from_asymptotic_inputs
      D es xu xuFinite xuIndex
      xuCylinder xuAsymptotic

  exact ⟨hmain,
    speed_from_endpoint_verified xu hmain⟩


#print axioms speed_rpow_eightThirds
#print axioms speed_physical_far_bound
#print axioms speed_physical_close_bound
#print axioms speed_from_endpoint_verified
#print axioms speed_obligation_verified
#print axioms paper_from_all_literature_inputs

#check paper_from_all_literature_inputs

end PlanarC43

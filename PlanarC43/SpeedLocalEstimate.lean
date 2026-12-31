import PlanarC43.SpeedIntrinsicFlatness

noncomputable section

open Set

namespace PlanarC43

/-- Membership in a ball after positive scaling. -/
theorem speed_scaled_mem_ball
    (r R : ℝ) (hr : 0 < r)
    (x : Plane) (hx : x ∈ B R) :
    r • x ∈ B (R * r) := by

  have hxn : ‖x‖ < R := by

    simpa [B, Metric.mem_ball, dist_zero_right]
      using hx

  change dist (r • x) (0 : Plane) < R * r

  rw [dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr]

  calc
    r * ‖x‖ < r * R :=
      mul_lt_mul_of_pos_left hxn hr
    _ = R * r := mul_comm _ _


/-- Xu's logarithmic estimate transferred back
    to the original field at an intrinsic radius. -/
theorem intrinsic_log_speed_of_flatness
    (δ C : ℝ)
    (hxu :
      ∀ f : ScalarField,
        InfinityHarmonic (Q 4) f →
        (∀ x ∈ Q 4, |f x - x 0| < δ) →
        (∀ x ∈ Q 1, 0 < ‖grad f x‖) ∧
        HolderBound (grad f) (Q 1) third C ∧
        HolderBound
          (fun x => Real.log ‖grad f x‖)
          (Q 1) twoThirds C)
    (w : ScalarField)
    (hw : InfinityHarmonic (B 1) w)
    (a r : ℝ)
    (haeq : a = ‖grad w 0‖)
    (ha : 0 < a)
    (hr : 0 < r)
    (h8 : 8 * r ≤ 1 / 2)
    (hd :
      ∀ x ∈ B (1 / 2),
        DifferentiableAt ℝ w x)
    (hflat :
      ∀ x ∈ B (8 * r),
        |w x - w 0 - (fderiv ℝ w 0) x| <
          δ * a * r)
    (y : Plane)
    (hy : ‖y‖ < r) :
    0 < ‖grad w y‖ ∧
      |Real.log (a / a) -
        Real.log (‖grad w y‖ / a)| ≤
        C * (‖y‖ / r)^twoThirds := by

  have hzero :
      (0 : Plane) ∈ B (1 / 2) := by

    norm_num [B, Metric.mem_ball]

  have hp : 0 < ‖grad w 0‖ := by

    rwa [← haeq]

  obtain ⟨T, hT⟩ :=
    exists_gradient_alignment (grad w 0) hp

  let c : ℝ := (a * r)⁻¹
  let b : ℝ := -c * w 0

  let s : ScalarField :=
    scaledField 0 r c b w

  let f : ScalarField :=
    orthogonalField T s

  have hc : 0 < c :=
    inv_pos.mpr (mul_pos ha hr)

  have hcr : c * r = a⁻¹ := by

    dsimp [c]

    field_simp [ha.ne', hr.ne']

  have hcancel : c * (r * a) = 1 := by

    dsimp [c]

    field_simp [ha.ne', hr.ne']


  -- The scaled field is harmonic on B 8.

  have hscaled :=
    scaledField_infinityHarmonic
      (B 1) w 0 r c b hr hc hw

  have hsub :
      B 8 ⊆ affinePoint 0 r ⁻¹' B 1 := by

    intro x hx

    change affinePoint 0 r x ∈ B 1

    have hxsmall :=
      speed_scaled_mem_ball r 8 hr x hx

    have hxlarge :
        r • x ∈ B 1 :=
      Metric.ball_subset_ball
        (show 8 * r ≤ (1 : ℝ) by
          linarith) hxsmall

    simpa [affinePoint] using hxlarge

  have hs :
      InfinityHarmonic (B 8) s :=
    infinityHarmonic_restrict
      (affinePoint 0 r ⁻¹' B 1)
      (B 8) s Metric.isOpen_ball
      hsub hscaled

  have hfball :
      InfinityHarmonic (B 8) f :=
    orthogonal_infinityHarmonic_ball T s 8 hs

  have hfQ :
      InfinityHarmonic (Q 4) f := by

    apply infinityHarmonic_restrict
      (B 8) (Q 4) f

    · first
      | exact square_isOpen 4
      | exact square_isOpen

    · exact square_four_subset_ball

    · exact hfball


  -- The rotated and scaled field satisfies
  -- Xu's affine-flatness hypothesis.

  have hfflat :
      ∀ x ∈ Q 4, |f x - x 0| < δ := by

    intro x hx

    have hx8 : x ∈ B 8 :=
      square_four_subset_ball hx

    have hTx8 : T x ∈ B 8 := by

      simpa [B, Metric.mem_ball, dist_zero_right]
        using hx8

    have hsmall :
        r • T x ∈ B (8 * r) :=
      speed_scaled_mem_ball r 8 hr
        (T x) hTx8

    have hlin :
        (fderiv ℝ w 0) (r • T x) =
          r * a * x 0 := by

      rw [map_smul,
          aligned_linear_part
            w T (hd 0 hzero) hT x,
          ← haeq]

      simp only [smul_eq_mul]

      ring

    have hrem := hflat (r • T x) hsmall

    rw [hlin] at hrem

    have heq :
        f x - x 0 =
          c * (w (r • T x) - w 0 -
            r * a * x 0) := by

      calc
        f x - x 0 =
            c * w (r • T x) -
              c * w 0 - x 0 := by

          simp [f, s, orthogonalField,
            scaledField, affinePoint,
            b, smul_eq_mul] <;> ring

        _ = c * w (r • T x) -
              c * w 0 -
              (c * (r * a)) * x 0 := by

          rw [hcancel, one_mul]

        _ = c * (w (r • T x) - w 0 -
              r * a * x 0) := by

          ring

    rw [heq, abs_mul, abs_of_pos hc]

    calc
      c * |w (r • T x) - w 0 -
          r * a * x 0| <
          c * (δ * a * r) :=
        mul_lt_mul_of_pos_left hrem hc

      _ = δ := by

        dsimp [c]

        field_simp [ha.ne', hr.ne'] <;> ring


  -- Apply Xu's theorem.

  obtain ⟨hpositive, hvector, hlog⟩ :=
    hxu f hfQ hfflat


  -- The gradient norm under rotation
  -- and amplitude scaling.

  have hnorm :
      ∀ x ∈ B 1,
        ‖grad f x‖ =
          ‖grad w (r • T x)‖ / a := by

    intro x hx

    have hx8 : x ∈ B 8 :=
      Metric.ball_subset_ball
        (by norm_num : (1 : ℝ) ≤ 8) hx

    have hTx8 : T x ∈ B 8 := by

      simpa [B, Metric.mem_ball, dist_zero_right]
        using hx8

    have hsmall :
        r • T x ∈ B (8 * r) :=
      speed_scaled_mem_ball r 8 hr
        (T x) hTx8

    have hbig :
        r • T x ∈ B (1 / 2) :=
      Metric.ball_subset_ball h8 hsmall

    have hdw :
        DifferentiableAt ℝ w
          (affinePoint 0 r (T x)) := by

      apply hd

      simpa [affinePoint] using hbig

    have hA :
        DifferentiableAt ℝ
          (affinePoint 0 r) (T x) := by

      unfold affinePoint

      fun_prop

    have hcomp :=
      hdw.comp (T x) hA

    have hds :
        DifferentiableAt ℝ s (T x) := by

      change DifferentiableAt ℝ
        (fun z =>
          c • w (affinePoint 0 r z) + b)
        (T x)

      first
      | exact (hcomp.const_smul c).add_const b
      | fun_prop

    change ‖grad (orthogonalField T s) x‖ =
      ‖grad w (r • T x)‖ / a

    rw [orthogonal_gradient T s x hds,
        T.symm.norm_map]

    change ‖grad (scaledField 0 r c b w)
      (T x)‖ = ‖grad w (r • T x)‖ / a

    rw [scaledField_gradient 0 r c b w
          (T x) hdw,
        norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos hc hr)]

    simp only [affinePoint, zero_add]

    rw [hcr, div_eq_mul_inv, mul_comm]


  -- Coordinates of the nearby point y.

  let ξ : Plane := r⁻¹ • T.symm y

  have hξnorm :
      ‖ξ‖ = ‖y‖ / r := by

    dsimp [ξ]

    rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr),
        T.symm.norm_map,
        div_eq_mul_inv, mul_comm]

  have hξ : ξ ∈ B 1 := by

    change dist ξ (0 : Plane) < 1

    rw [dist_zero_right, hξnorm]

    apply (div_lt_iff₀ hr).mpr

    simpa using hy

  have hback : r • T ξ = y := by

    simp [ξ, map_smul, smul_smul, hr.ne']

  have hzero1 : (0 : Plane) ∈ B 1 := by

    norm_num [B, Metric.mem_ball]

  have hzeroQ : (0 : Plane) ∈ Q 1 :=
    unit_ball_subset_square hzero1

  have hξQ : ξ ∈ Q 1 :=
    unit_ball_subset_square hξ

  have hnormzero :
      ‖grad f 0‖ = a / a := by

    simpa [← haeq] using hnorm 0 hzero1

  have hnormξ :
      ‖grad f ξ‖ =
        ‖grad w y‖ / a := by

    rw [hnorm ξ hξ, hback]

  have hb : 0 < ‖grad w y‖ := by

    have hh := hpositive ξ hξQ

    rw [hnormξ] at hh

    by_contra! hbad

    have hnonpos :=
      div_nonpos_of_nonpos_of_nonneg
        hbad ha.le

    linarith

  refine ⟨hb, ?_⟩

  have hh := hlog 0 hzeroQ ξ hξQ

  change
    dist (Real.log ‖grad f 0‖)
      (Real.log ‖grad f ξ‖) ≤
      C * (dist (0 : Plane) ξ)^twoThirds
    at hh

  rw [hnormzero, hnormξ, Real.dist_eq,
      dist_zero_left, hξnorm] at hh

  exact hh


/-- The centered squared-gradient estimate,
    when the gradient at the center is the larger
    of the two gradients. -/
theorem normalized_center_speed_ordered
    (main : MainTheorem)
    (xu : XuFlat) :
    ∃ L : ℝ, 0 < L ∧
      ∀ w : ScalarField, Normalized w →
        ∀ y ∈ B (1 / 2),
          ‖grad w y‖ ≤ ‖grad w 0‖ →
          |speedSquared w 0 -
            speedSquared w y| ≤
            L * ‖y‖^twoThirds := by

  obtain ⟨δ, C, hδ, hC, hxu⟩ := xu

  obtain ⟨K, hK, hintrinsic⟩ :=
    intrinsic_speed_flatness_from_main
      main δ hδ

  let L : ℝ :=
    max (K^2) (2 * C * K^2)

  have hL : 0 < L :=
    lt_of_lt_of_le
      (by positivity : 0 < K^2)
      (le_max_left _ _)

  refine ⟨L, hL, ?_⟩

  intro w hw y hy horder

  let a : ℝ := ‖grad w 0‖
  let b : ℝ := ‖grad w y‖
  let r : ℝ := (a / K)^3

  have ha : 0 ≤ a :=
    norm_nonneg _

  have hb : 0 ≤ b :=
    norm_nonneg _

  have hba : b ≤ a :=
    horder

  change |a^2 - b^2| ≤ L * ‖y‖^twoThirds

  by_cases hfar : r ≤ ‖y‖

  · calc
      |a^2 - b^2| ≤ K^2 * ‖y‖^twoThirds :=
        speed_distant_pair
          a b K ‖y‖ ha hb hba hK hfar

      _ ≤ L * ‖y‖^twoThirds :=

        mul_le_mul_of_nonneg_right
          (le_max_left _ _)
          (Real.rpow_nonneg (norm_nonneg y) _)

  · have hanonzero : 0 < a := by

      by_contra! hbad

      have ha0 : a = 0 :=
        le_antisymm hbad ha

      apply hfar

      simpa [r, ha0] using norm_nonneg y

    have hnear : ‖y‖ < r :=
      lt_of_not_ge hfar

    obtain ⟨hr, h8, hd, hflat⟩ :=
      hintrinsic w hw a rfl hanonzero r rfl

    obtain ⟨hbpos, hlog⟩ :=
      intrinsic_log_speed_of_flatness
        δ C hxu w hw.1 a r rfl
        hanonzero hr h8 hd hflat y hnear

    have hlog' :
        |Real.log (a / a) -
          Real.log (b / a)| ≤
          C * (‖y‖ / (a / K)^3)^twoThirds :=
      hlog

    calc
      |a^2 - b^2| ≤
          2 * C * K^2 * ‖y‖^twoThirds :=
        speed_nearby_pair
          a b K ‖y‖ C hbpos hba hK
          (norm_nonneg y) hlog'

      _ ≤ L * ‖y‖^twoThirds :=

        mul_le_mul_of_nonneg_right
          (le_max_right _ _)
          (Real.rpow_nonneg (norm_nonneg y) _)


#print axioms speed_scaled_mem_ball
#print axioms intrinsic_log_speed_of_flatness
#print axioms normalized_center_speed_ordered

end PlanarC43

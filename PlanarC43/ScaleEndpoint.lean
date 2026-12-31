import PlanarC43.ModelStability

noncomputable section
open Set Filter
open scoped Topology

namespace PlanarC43

/-- The inverse affine map sends the
    physical half-ball to the unit half-ball. -/
theorem inverseAffine_halfBall
    (a x : Plane)
    (R : ℝ)
    (hR : 0 < R)
    (hx : x ∈ Metric.ball a (R/2)) :
    affinePoint (-(R⁻¹ • a)) R⁻¹ x ∈
      B (1/2) := by

  let a' : Plane := -(R⁻¹ • a)

  have ha :
      affinePoint a' R⁻¹ a = 0 := by

    have hh :=
      affinePoint_left_inverse
        a (0 : Plane) R (ne_of_gt hR)

    simpa only [a', affinePoint,
      smul_zero, add_zero] using hh

  have hd :=
    affinePoint_dist
      a' x a R⁻¹ (inv_pos.mpr hR)

  rw [ha] at hd

  change
    dist (affinePoint a' R⁻¹ x) 0 <
      1/2

  rw [hd]

  have hxd : dist x a < R/2 := hx

  calc
    _ < R⁻¹*(R/2) :=
      mul_lt_mul_of_pos_left
        hxd (inv_pos.mpr hR)

    _ = 1/2 := by
      field_simp [ne_of_gt hR]


/-- Affine transformations are C¹. -/
theorem affinePoint_contDiff_one
    (a : Plane) (r : ℝ) :
    ContDiff ℝ 1 (affinePoint a r) := by

  have ha :
      ContDiff ℝ 1 (fun _ : Plane => a) :=
    contDiff_const

  have hr :
      ContDiff ℝ 1 (fun _ : Plane => r) :=
    contDiff_const

  have hi :
      ContDiff ℝ 1 (fun x : Plane => x) :=
    contDiff_id

  unfold affinePoint

  exact ha.add (hr.smul hi)


/-- Exact cancellation of the fractional
    powers introduced by spatial scaling. -/
theorem endpoint_power_cancellation
    (R : ℝ) (hR : 0 < R) :
    R^fourThirds = R*R^third ∧
    R^third*(R⁻¹)^third = 1 := by

  constructor

  · have he :
        fourThirds = 1+third := by
      norm_num [fourThirds, third]

    rw [he, Real.rpow_add hR,
      Real.rpow_one]

  · rw [← Real.mul_rpow hR.le
        (inv_nonneg.mpr hR.le),
      mul_inv_cancel₀ (ne_of_gt hR),
      Real.one_rpow]


/-- Transfer regularity from the normalized
    solution to the original physical ball. -/
theorem endpoint_scale_positive
    (es : EvansSavin)
    (endpoint : NormalizedEndpoint) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (u : ScalarField)
        (a : Plane) (R m : ℝ),
        0 < R →
        0 < m →
        InfinityHarmonic
          (Metric.ball a R) u →
        OscLE u (Metric.ball a R) m →
        ContDiffOn ℝ 1 u
          (Metric.ball a (R/2)) ∧
        (∀ x ∈ Metric.ball a (R/2),
          R*‖grad u x‖ ≤ K*m) ∧
        (∀ x ∈ Metric.ball a (R/2),
          ∀ y ∈ Metric.ball a (R/2),
            R^fourThirds *
              dist (grad u x) (grad u y) ≤
            K*m*(dist x y)^third) := by

  obtain ⟨CE, α, hCE, hα, hES⟩ := es

  obtain ⟨CH, hCH, hEndpoint⟩ :=
    endpoint

  let K : ℝ := max CE CH

  have hK : 0 < K :=
    lt_of_lt_of_le hCE
      (le_max_left _ _)

  refine ⟨K, hK, ?_⟩

  intro u a R m hR hm hu hosc

  have hR0 : R ≠ 0 := ne_of_gt hR
  have hm0 : m ≠ 0 := ne_of_gt hm

  let w : ScalarField :=
    scaledField a R m⁻¹ 0 u

  let a' : Plane :=
    -(R⁻¹ • a)

  -- Normalize the equation.

  have hw :
      InfinityHarmonic (B 1) w :=
    infinityHarmonic_rescale_ball
      u a R m⁻¹ 0 hR
      (inv_pos.mpr hm) hu

  have hwosc :
      OscLE w (B 1) 1 := by

    have hh :=
      rescale_ball_oscLE
        u a R m⁻¹ 0 m hR
        (inv_nonneg.mpr hm.le) hosc

    rw [inv_mul_cancel₀ hm0] at hh

    exact hh

  have hnorm : Normalized w :=
    ⟨hw, hwosc⟩

  -- Normalized regularity estimates.

  have hregular :=
    hES w 1 (by norm_num) hw hwosc

  have hwC1 :
      ContDiffOn ℝ 1 w (B (1/2)) :=
    hregular.1

  have hwGrad :
      GradBound w (B (1/2)) CE := by

    simpa only [mul_one]
      using hregular.2.1

  have hwHolder :
      HolderBound
        (grad w) (B (1/2)) third CH :=
    hEndpoint w hnorm

  -- Recover the original solution.

  have hback :
      scaledField a' R⁻¹ m 0 w = u := by

    funext x

    simp only [w, scaledField,
      smul_eq_mul, add_zero]

    rw [affinePoint_right_inverse
      a x R hR0]

    rw [← mul_assoc,
      mul_inv_cancel₀ hm0, one_mul]

  have hmaps :
      MapsTo (affinePoint a' R⁻¹)
        (Metric.ball a (R/2))
        (B (1/2)) :=
    fun x hx =>
      inverseAffine_halfBall a x R hR hx

  -- Transfer C¹ regularity.

  have hcomp :
      ContDiffOn ℝ 1
        (fun x : Plane =>
          w (affinePoint a' R⁻¹ x))
        (Metric.ball a (R/2)) :=
    hwC1.comp
      (affinePoint_contDiff_one
        a' R⁻¹).contDiffOn
      hmaps

  have hc :
      ContDiffOn ℝ 1
        (fun _ : Plane => m)
        (Metric.ball a (R/2)) :=
    contDiff_const.contDiffOn

  have huC1 :
      ContDiffOn ℝ 1 u
        (Metric.ball a (R/2)) := by

    have hh :
        ContDiffOn ℝ 1
          (scaledField a' R⁻¹ m 0 w)
          (Metric.ball a (R/2)) := by

      change ContDiffOn ℝ 1
        (fun x : Plane =>
          m * w (affinePoint a' R⁻¹ x) + (0 : ℝ))
        (Metric.ball a (R/2))

      simpa only [add_zero] using hc.mul hcomp

    rw [hback] at hh

    exact hh

  -- Transfer the gradient.

  have hgradient
      (x : Plane)
      (hx : x ∈ Metric.ball a (R/2)) :
      grad u x =
        (m*R⁻¹) •
          grad w (affinePoint a' R⁻¹ x) := by

    have hmem := hmaps hx

    have hopen : IsOpen (B (1/2)) :=
      Metric.isOpen_ball

    have hAt : ContDiffAt ℝ 1 w
        (affinePoint a' R⁻¹ x) :=
      hwC1.contDiffAt
        (hopen.mem_nhds hmem)

    have hd :
        DifferentiableAt ℝ w
          (affinePoint a' R⁻¹ x) :=
      hAt.differentiableAt (by norm_num)

    have hh :=
      scaledField_gradient
        a' R⁻¹ m 0 w x hd

    rw [hback] at hh

    exact hh

  have hfactor : 0 ≤ m*R⁻¹ :=
    mul_nonneg hm.le
      (inv_nonneg.mpr hR.le)

  obtain ⟨hpow, hcancel⟩ :=
    endpoint_power_cancellation R hR

  refine ⟨huC1, ?_, ?_⟩

  · -- Scale-invariant gradient bound.

    intro x hx

    have hg :=
      hwGrad (affinePoint a' R⁻¹ x)
        (hmaps hx)

    rw [hgradient x hx,
      norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hfactor]

    calc
      R*((m*R⁻¹)*
        ‖grad w (affinePoint a' R⁻¹ x)‖) ≤
          R*((m*R⁻¹)*CE) := by

        gcongr

      _ = CE*m := by
        field_simp [hR0] <;> ring

      _ ≤ K*m :=
        mul_le_mul_of_nonneg_right
          (le_max_left _ _) hm.le

  · -- Scale-invariant endpoint estimate.

    intro x hx y hy

    let ξ : Plane :=
      affinePoint a' R⁻¹ x

    let ζ : Plane :=
      affinePoint a' R⁻¹ y

    have hxy :
        dist ξ ζ = R⁻¹*dist x y :=
      affinePoint_dist
        a' x y R⁻¹ (inv_pos.mpr hR)

    have hh :=
      hwHolder ξ (hmaps hx)
        ζ (hmaps hy)

    have hgrad :
        dist (grad u x) (grad u y) =
          (m*R⁻¹) *
            dist (grad w ξ) (grad w ζ) := by

      rw [hgradient x hx,
        hgradient y hy]

      simp only [ξ, ζ, dist_eq_norm,
        ← smul_sub, norm_smul,
        Real.norm_eq_abs,
        abs_of_nonneg hfactor]

    have hxyPow :
        (dist ξ ζ)^third =
          (R⁻¹)^third*(dist x y)^third := by

      rw [hxy,
        Real.mul_rpow
          (inv_nonneg.mpr hR.le)
          dist_nonneg]

    calc
      R^fourThirds *
          dist (grad u x) (grad u y) =
        R^fourThirds *
          ((m*R⁻¹) *
            dist (grad w ξ) (grad w ζ)) := by

        rw [hgrad]

      _ ≤ R^fourThirds *
          ((m*R⁻¹) *
            (CH*(dist ξ ζ)^third)) := by

        gcongr

      _ = CH*m*(dist x y)^third := by

        rw [hpow, hxyPow]

        calc
          _ = (R*R⁻¹) *
              (R^third*(R⁻¹)^third) *
              (CH*m*(dist x y)^third) := by
            ring

          _ = _ := by
            rw [mul_inv_cancel₀ hR0,
              hcancel]
            ring

      _ ≤ K*m*(dist x y)^third :=

        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (le_max_right _ _) hm.le)
          (Real.rpow_nonneg
            dist_nonneg _)


/-- Remove the auxiliary positive upper
    bound, including when M = 0. -/
theorem bound_of_positive_majorants
    (A L M : ℝ)
    (hL : 0 ≤ L)
    (hM : 0 ≤ M)
    (h : ∀ m : ℝ, 0 < m → M ≤ m →
      A ≤ L*m) :
    A ≤ L*M := by

  by_cases hpos : 0 < M

  · exact h M hpos le_rfl

  · have hzero : M = 0 := by
      linarith

    rw [hzero, mul_zero]

    by_contra! hA

    let m : ℝ := A/(L+1)

    have hL1 : 0 < L+1 := by
      linarith

    have hm : 0 < m :=
      div_pos hA hL1

    have hMm : M ≤ m := by
      rw [hzero]
      exact hm.le

    have hh := h m hm hMm

    have hmul : (L+1)*m = A := by
      dsimp [m]
      field_simp [ne_of_gt hL1]

    nlinarith only [hh, hmul, hm]


/-- Discharge the original ScaleEndpoint
    obligation, including zero oscillation. -/
theorem scale_endpoint_verified :
    ScaleEndpoint := by

  unfold ScaleEndpoint

  intro es endpoint

  obtain ⟨K, hK, hscale⟩ :=
    endpoint_scale_positive es endpoint

  refine ⟨K, hK, ?_⟩

  intro u a R M hR hM hu hosc

  have hmajor (m : ℝ) (hm : M ≤ m) :
      OscLE u (Metric.ball a R) m := by

    intro x hx y hy

    exact (hosc x hx y hy).trans hm

  have hM1 : 0 < M+1 := by
    linarith

  have hreg :=
    hscale u a R (M+1) hR hM1 hu
      (hmajor (M+1) (by linarith))

  refine ⟨hreg.1, ?_, ?_⟩

  · intro x hx

    apply bound_of_positive_majorants
      (R*‖grad u x‖) K M hK.le hM

    intro m hm hMm

    exact (hscale u a R m hR hm hu
      (hmajor m hMm)).2.1 x hx

  · intro x hx y hy

    have hD :
        0 ≤ (dist x y)^third :=
      Real.rpow_nonneg dist_nonneg _

    have hh :
        R^fourThirds *
          dist (grad u x) (grad u y) ≤
        (K*(dist x y)^third)*M := by

      apply bound_of_positive_majorants
        _ _ M
        (mul_nonneg hK.le hD) hM

      intro m hm hMm

      have hxy :=
        (hscale u a R m hR hm hu
          (hmajor m hMm)).2.2 x hx y hy

      calc
        _ ≤ K*m*(dist x y)^third :=
          hxy
        _ = _ := by ring

    calc
      _ ≤ (K*(dist x y)^third)*M := hh
      _ = _ := by ring


/-- Paper-level theorem with the scaling
    obligation also discharged. -/
theorem paper_with_verified_scaling
    (es : EvansSavin)
    (xu : XuFlat)
    (localProof : NonzeroFromLiterature)
    (degree : DegreeReduction)
    (crossingProof : FirstCrossingCompactness)
    (criticalProof : CriticalFromStability)
    (speedProof : SpeedFromEndpoint) :
    MainTheorem ∧ SpeedTheorem := by

  exact paper_with_verified_stability
    es xu localProof degree
    crossingProof criticalProof
    scale_endpoint_verified speedProof


#print axioms inverseAffine_halfBall
#print axioms affinePoint_contDiff_one
#print axioms endpoint_power_cancellation
#print axioms endpoint_scale_positive
#print axioms bound_of_positive_majorants
#print axioms scale_endpoint_verified
#print axioms paper_with_verified_scaling

end PlanarC43

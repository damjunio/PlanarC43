import PlanarC43.TwoPointStability

noncomputable section
open Set Filter
open scoped Topology

namespace PlanarC43

/-- Interior differentiability obtained
    from Evans-Savin by local normalization.

    No global oscillation bound on B 2
    is required. -/
theorem interior_differentiable_of_evansSavin
    (es : EvansSavin)
    (v : ScalarField)
    (hv : InfinityHarmonic (B 2) v) :
    ∀ y ∈ B 2,
      DifferentiableAt ℝ v y := by

  obtain ⟨C, α, hC, hα, hES⟩ := es

  intro y hy

  have hyn : ‖y‖ < 2 := by
    simpa only [B, Metric.mem_ball,
      dist_zero_right] using hy

  have hopen : IsOpen (B 2) :=
    Metric.isOpen_ball

  have hcont : ContinuousAt v y :=
    hv.1.continuousAt
      (hopen.mem_nhds hy)

  -- Continuity supplies a local
  -- oscillation bound.

  obtain ⟨δ, hδ, hnear⟩ :=
    Metric.continuousAt_iff.mp
      hcont 1 (by norm_num)

  let r : ℝ :=
    min δ (2-‖y‖)

  have hr : 0 < r := by

    dsimp [r]

    exact lt_min hδ (by linarith)

  have hrδ : r ≤ δ :=
    min_le_left _ _

  have hrboundary : r ≤ 2-‖y‖ :=
    min_le_right _ _

  have hsub :
      Metric.ball y r ⊆ B 2 := by

    intro x hx

    have hxnorm : ‖x-y‖ < r := by
      simpa only [Metric.mem_ball,
        dist_eq_norm] using hx

    have htri :
        ‖x‖ ≤ ‖x-y‖+‖y‖ := by

      calc
        ‖x‖ = ‖(x-y)+y‖ := by
          rw [sub_add_cancel]

        _ ≤ _ := norm_add_le _ _

    change x ∈ Metric.ball 0 2

    rw [Metric.mem_ball, dist_zero_right]

    linarith only
      [hxnorm, htri, hrboundary]

  have hvball :
      InfinityHarmonic
        (Metric.ball y r) v :=
    infinityHarmonic_restrict
      (B 2) (Metric.ball y r)
      v Metric.isOpen_ball hsub hv

  have hosc :
      OscLE v (Metric.ball y r) 2 := by

    intro x hx z hz

    have hxδ : dist x y < δ :=
      lt_of_lt_of_le hx hrδ

    have hzδ : dist z y < δ :=
      lt_of_lt_of_le hz hrδ

    have hxv :
        dist (v x) (v y) < 1 :=
      hnear hxδ

    have hzv :
        dist (v z) (v y) < 1 :=
      hnear hzδ

    have htri :
        dist (v x) (v z) ≤
          dist (v x) (v y) +
            dist (v z) (v y) := by

      simpa only [dist_comm (v y) (v z)]
        using dist_triangle (v x) (v y) (v z)

    have hbound :
        dist (v x) (v z) ≤ 2 := by
      linarith only [hxv, hzv, htri]

    simpa only [dist_eq_norm, Real.norm_eq_abs]
      using hbound

  -- Normalize the local ball.

  let w : ScalarField :=
    scaledField y r 1 0 v

  have hw :
      InfinityHarmonic (B 1) w :=
    infinityHarmonic_rescale_ball
      v y r 1 0 hr (by norm_num) hvball

  have hwosc :
      OscLE w (B 1) 2 := by

    have hh :=
      rescale_ball_oscLE
        v y r 1 0 2 hr
        (by norm_num) hosc

    simpa only [w, one_mul] using hh

  have hwC1 :
      ContDiffOn ℝ 1 w (B (1/2)) :=
    (hES w 2 (by norm_num)
      hw hwosc).1

  have hzero :
      (0 : Plane) ∈ B (1/2) := by
    norm_num [B, Metric.mem_ball]

  have hwopen : IsOpen (B (1/2)) :=
    Metric.isOpen_ball

  have hwAt : ContDiffAt ℝ 1 w 0 :=
    hwC1.contDiffAt
      (hwopen.mem_nhds hzero)

  have hwd : DifferentiableAt ℝ w 0 :=
    hwAt.differentiableAt (by norm_num)

  -- Transport differentiability back
  -- through the inverse affine map.

  let a' : Plane :=
    -(r⁻¹ • y)

  have hinv :
      affinePoint a' r⁻¹ y = 0 := by

    have hh :=
      affinePoint_left_inverse
        y (0 : Plane) r (ne_of_gt hr)

    simpa only [a', affinePoint,
      smul_zero, add_zero] using hh

  have hwd' :
      DifferentiableAt ℝ w
        (affinePoint a' r⁻¹ y) := by

    rw [hinv]

    exact hwd

  have hback :
      scaledField a' r⁻¹ 1 0 w = v := by

    funext x

    simp only [w, scaledField,
      one_smul, add_zero]

    exact congrArg v
      (affinePoint_right_inverse
        y x r (ne_of_gt hr))

  have hscaled :=
    (scaledField_hasFDerivAt
      a' r⁻¹ 1 (0 : ℝ)
      w y hwd').differentiableAt

  rw [hback] at hscaled

  exact hscaled


/-- The complete quantitative model
    stability theorem.

    The nonlinear geometric reduction
    and the nonzero-slope estimate remain
    explicit hypotheses. -/
theorem model_stability_verified
    (es : EvansSavin)
    (degree : DegreeReduction)
    (hNS : NonzeroSlope) :
    ModelStability := by

  obtain ⟨δdeg, hδdeg, hdegree⟩ :=
    degree

  obtain ⟨δrad, ρ, hδrad,
    hρ, hρsmall, hrad⟩ :=
    radial_growth_fixed_disk

  obtain ⟨Cinv, hCinv, hInv⟩ :=
    inverse_comparison_verified

  obtain ⟨K, hK, hHolder⟩ :=
    radial_to_uniform_holder hNS

  let ε₀ : ℝ :=
    min δdeg (min δrad (1/3))

  have hε₀ : 0 < ε₀ := by

    dsimp [ε₀]

    exact lt_min hδdeg
      (lt_min hδrad (by norm_num))

  refine ⟨ε₀, ρ, max Cinv K,
    hε₀, hρ, hρsmall,
    lt_of_lt_of_le hCinv
      (le_max_left _ _), ?_⟩

  intro v ε hv hε hsmall hclose

  have hεdeg : ε ≤ δdeg :=
    hsmall.trans (min_le_left _ _)

  have hεrest :
      ε ≤ min δrad (1/3) :=
    hsmall.trans (min_le_right _ _)

  have hεrad : ε ≤ δrad :=
    hεrest.trans (min_le_left _ _)

  have hεthird : ε ≤ 1/3 :=
    hεrest.trans (min_le_right _ _)

  have hcloseDeg :
      GradClose v δdeg := by

    intro x hx

    exact (hclose x hx).trans hεdeg

  -- Geometric reduction.

  obtain ⟨z, hz, hboundary, hcoord⟩ :=
    hdegree v hv hcloseDeg

  -- Uniform radial growth in B (4*rho).

  obtain ⟨hzρ, hradial⟩ :=
    hrad v z ε hε hεrad
      hclose hz hcoord

  -- Evans-Savin provides the required
  -- differentiability.

  have hd :
      ∀ x ∈ B (4*ρ),
        DifferentiableAt ℝ v x := by

    intro x hx

    apply interior_differentiable_of_evansSavin
      es v hv x

    have hxn : ‖x‖ < 4*ρ := by

      simpa only [B, Metric.mem_ball,
        dist_zero_right] using hx

    change x ∈ Metric.ball 0 2

    rw [Metric.mem_ball, dist_zero_right]

    linarith

  -- Uniform two-point regularity.

  have hholder :
      HolderBound
        (grad v) (B ρ) third K :=
    hHolder v z ρ hρ hρsmall
      hzρ hv hd hradial

  -- Assemble the original statement
  -- of ModelStability.

  refine ⟨z, hz.1, hz.2.1,
    hz.2.2, ?_, ?_⟩

  · intro p hp hpsmall

    have hp₁ : ‖p‖ < 1 := by

      calc
        ‖p‖ ≤ Real.exp (-2) :=
          hpsmall

        _ < 1 := by

          rw [← Real.exp_zero]

          exact Real.exp_lt_exp.mpr
            (by norm_num)

    constructor

    · -- Existence and uniqueness
      -- of inverse gradient points.

      obtain ⟨X, h, hX, hh, hheat,
        hdata, hunique, hcenter⟩ :=
        hcoord

      exact hunique p hp hp₁

    · -- Quantitative inverse comparison.

      intro x hx hxp

      have hpx :
          0 < ‖grad v x‖ := by

        rw [hxp]

        exact hp

      have hpxsmall :
          ‖grad v x‖ ≤ Real.exp (-2) := by

        rw [hxp]

        exact hpsmall

      have hi :=
        hInv v z ε hε hεthird
          hclose hz hcoord
          x hx hpx hpxsmall

      rw [hxp] at hi

      calc
        ‖x-z-cubicInverse p‖ ≤
            Cinv*ε*‖p‖^3 :=
          hi

        _ ≤ (max Cinv K)*ε*‖p‖^3 :=

          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (le_max_left _ _) hε)
            (by positivity)

  · -- Use the same constant for
    -- the Holder and inverse estimates.

    intro x hx y hy

    calc
      dist (grad v x) (grad v y) ≤
          K*(dist x y)^third :=
        hholder x hx y hy

      _ ≤ (max Cinv K)*(dist x y)^third :=
        mul_le_mul_of_nonneg_right
          (le_max_right _ _)
          (Real.rpow_nonneg dist_nonneg _)


/-- Discharge the original stability
    implication, using the already
    verified inverse comparison. -/
theorem stability_from_geometry_verified
    (es : EvansSavin) :
    StabilityFromGeometry := by

  unfold StabilityFromGeometry

  intro degree _ hNS

  exact model_stability_verified
    es degree hNS


/-- Paper-level theorem with the Fourier,
    inverse comparison and quantitative
    model stability obligations discharged. -/
theorem paper_with_verified_stability
    (es : EvansSavin)
    (xu : XuFlat)
    (localProof : NonzeroFromLiterature)
    (degree : DegreeReduction)
    (crossingProof : FirstCrossingCompactness)
    (criticalProof : CriticalFromStability)
    (scalingProof : ScaleEndpoint)
    (speedProof : SpeedFromEndpoint) :
    MainTheorem ∧ SpeedTheorem := by

  exact paper_with_verified_inverse
    es xu localProof degree
    (stability_from_geometry_verified es)
    crossingProof criticalProof
    scalingProof speedProof


#print axioms interior_differentiable_of_evansSavin
#print axioms model_stability_verified
#print axioms stability_from_geometry_verified
#print axioms paper_with_verified_stability

end PlanarC43

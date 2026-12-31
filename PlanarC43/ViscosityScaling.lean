import PlanarC43.Scaling

noncomputable section
open Set Filter
open scoped Topology

namespace PlanarC43

/-- Continuity of the affine spatial map. -/
theorem affinePoint_continuous
    (a : Plane) (r : ℝ) :
    Continuous (affinePoint a r) := by

  have ha :
      Continuous (fun _ : Plane => a) :=
    continuous_const

  have hr :
      Continuous (fun _ : Plane => r) :=
    continuous_const

  have hi :
      Continuous (fun x : Plane => x) :=
    continuous_id

  unfold affinePoint

  exact ha.add (hr.smul hi)


/-- Positive scaling preserves viscosity
    infinity harmonicity on arbitrary domains. -/
theorem scaledField_infinityHarmonic
    (Ω : Set Plane)
    (u : ScalarField)
    (a : Plane)
    (r c b : ℝ)
    (hr : 0 < r)
    (hc : 0 < c)
    (hu : InfinityHarmonic Ω u) :
    InfinityHarmonic
      ((affinePoint a r) ⁻¹' Ω)
      (scaledField a r c b u) := by

  constructor

  · -- Continuity of the rescaled solution.

    have hmaps :
        MapsTo (affinePoint a r)
          ((affinePoint a r) ⁻¹' Ω) Ω :=
      fun _ hy => hy

    have hcomp :
        ContinuousOn
          (fun x : Plane =>
            u (affinePoint a r x))
          ((affinePoint a r) ⁻¹' Ω) :=
      hu.1.comp
        (affinePoint_continuous a r).continuousOn
        hmaps

    change ContinuousOn
      (fun x : Plane =>
        c * u (affinePoint a r x) + b)
      ((affinePoint a r) ⁻¹' Ω)

    exact
      (continuousOn_const.mul hcomp).add
        continuousOn_const

  · -- Transport of viscosity test functions.

    intro x hx φ hφ

    have hr0 : r ≠ 0 := ne_of_gt hr
    have hc0 : c ≠ 0 := ne_of_gt hc

    have hri : 0 < r⁻¹ :=
      inv_pos.mpr hr

    have hci : 0 < c⁻¹ :=
      inv_pos.mpr hc

    let a' : Plane := -(r⁻¹ • a)

    let ψ : ScalarField :=
      scaledField a' r⁻¹ c⁻¹
        (-(c⁻¹*b)) φ

    have hψ : ContDiff ℝ 2 ψ :=
      scaledField_contDiff
        a' r⁻¹ c⁻¹ (-(c⁻¹*b)) φ hφ

    -- The two affine maps are inverse.

    have hleft :
        affinePoint a' r⁻¹
          (affinePoint a r x) = x :=
      affinePoint_left_inverse a x r hr0

    have hright (y : Plane) :
        affinePoint a r
          (affinePoint a' r⁻¹ y) = y :=
      affinePoint_right_inverse a y r hr0

    -- Exact relation between test differences.

    have hdiff (y : Plane) :
        c * (u y - ψ y) =
          scaledField a r c b u
            (affinePoint a' r⁻¹ y) -
          φ (affinePoint a' r⁻¹ y) := by

      change
        c * (u y -
          (c⁻¹ * φ (affinePoint a' r⁻¹ y) +
            -(c⁻¹*b))) =
        c * u (affinePoint a r
          (affinePoint a' r⁻¹ y)) + b -
          φ (affinePoint a' r⁻¹ y)

      rw [hright y]

      field_simp [hc0] <;> ring

    have hdiff_center :
        c * (u (affinePoint a r x) -
          ψ (affinePoint a r x)) =
        scaledField a r c b u x - φ x := by

      have h := hdiff (affinePoint a r x)

      rw [hleft] at h

      exact h

    -- Transport of the touching neighborhood.

    have hnear
        (d : ℝ) (y : Plane)
        (hy : y ∈ Ω ∩
          Metric.ball (affinePoint a r x)
            (r*d)) :
        affinePoint a' r⁻¹ y ∈
          ((affinePoint a r) ⁻¹' Ω) ∩
            Metric.ball x d := by

      constructor

      · change affinePoint a r
          (affinePoint a' r⁻¹ y) ∈ Ω

        rw [hright y]

        exact hy.1

      · change
          dist (affinePoint a' r⁻¹ y) x < d

        have hd :=
          affinePoint_dist a' y
            (affinePoint a r x) r⁻¹ hri

        rw [hleft] at hd

        have hyball :
            dist y (affinePoint a r x) <
              r*d :=
          hy.2

        rw [hd]

        calc
          _ < r⁻¹ * (r*d) :=
            mul_lt_mul_of_pos_left
              hyball hri

          _ = d := by
            rw [← mul_assoc,
              inv_mul_cancel₀ hr0,
              one_mul]

    -- Upper touching tests.

    have hupper :
        UpperTouch
          ((affinePoint a r) ⁻¹' Ω)
          (scaledField a r c b u) φ x →
        UpperTouch Ω u ψ
          (affinePoint a r x) := by

      intro ht

      obtain ⟨d, hd, htouch⟩ := ht

      refine ⟨r*d, mul_pos hr hd, ?_⟩

      intro y hy

      apply (mul_le_mul_left hc).mp

      rw [hdiff y, hdiff_center]

      exact htouch
        (affinePoint a' r⁻¹ y)
        (hnear d y hy)

    -- Lower touching tests.

    have hlower :
        LowerTouch
          ((affinePoint a r) ⁻¹' Ω)
          (scaledField a r c b u) φ x →
        LowerTouch Ω u ψ
          (affinePoint a r x) := by

      intro ht

      obtain ⟨d, hd, htouch⟩ := ht

      refine ⟨r*d, mul_pos hr hd, ?_⟩

      intro y hy

      apply (mul_le_mul_left hc).mp

      rw [hdiff_center, hdiff y]

      exact htouch
        (affinePoint a' r⁻¹ y)
        (hnear d y hy)

    -- The infinity Laplacian transforms
    -- by a strictly positive factor.

    have hscale :
        infinityLaplacian ψ
          (affinePoint a r x) =
        (c⁻¹)^3 * (r⁻¹)^4 *
          infinityLaplacian φ x := by

      dsimp only [ψ]

      rw [infinityLaplacian_scaling
          a' r⁻¹ c⁻¹ (-(c⁻¹*b))
          φ (affinePoint a r x) hφ,
        hleft]

    have hfactor :
        0 < (c⁻¹)^3 * (r⁻¹)^4 := by
      positivity

    have hxΩ :
        affinePoint a r x ∈ Ω :=
      hx

    have hP :=
      hu.2 (affinePoint a r x)
        hxΩ ψ hψ

    constructor

    · -- Viscosity subsolution inequality.

      intro ht

      have hh :=
        hP.1 (hupper ht)

      rw [hscale] at hh

      by_contra! hn

      have hneg :=
        mul_neg_of_pos_of_neg
          hfactor hn

      linarith

    · -- Viscosity supersolution inequality.

      intro ht

      have hh :=
        hP.2 (hlower ht)

      rw [hscale] at hh

      by_contra! hp

      have hpos :=
        mul_pos hfactor hp

      linarith


/-- Normalization of an arbitrary ball
    to the unit ball. -/
theorem infinityHarmonic_rescale_ball
    (u : ScalarField)
    (a : Plane)
    (r c b : ℝ)
    (hr : 0 < r)
    (hc : 0 < c)
    (hu : InfinityHarmonic
      (Metric.ball a r) u) :
    InfinityHarmonic (B 1)
      (scaledField a r c b u) := by

  have h :=
    scaledField_infinityHarmonic
      (Metric.ball a r)
      u a r c b hr hc hu

  rw [affinePoint_preimage_ball a r hr] at h

  exact h


/-- Restriction to a smaller domain. -/
theorem infinityHarmonic_restrict
    (Ω U : Set Plane)
    (u : ScalarField)
    (hU : IsOpen U)
    (hsub : U ⊆ Ω)
    (hu : InfinityHarmonic Ω u) :
    InfinityHarmonic U u := by

  constructor

  · exact hu.1.mono hsub

  · intro x hx φ hφ

    have hxΩ : x ∈ Ω :=
      hsub hx

    have hP := hu.2 x hxΩ φ hφ

    have hxnhds : U ∈ 𝓝 x :=
      hU.mem_nhds hx

    obtain ⟨s, hs, hball⟩ :=
      Metric.mem_nhds_iff.mp hxnhds

    constructor

    · intro ht

      obtain ⟨d, hd, htouch⟩ := ht

      apply hP.1

      refine ⟨min d s, lt_min hd hs, ?_⟩

      intro y hy

      have hyn :
          dist y x < min d s :=
        hy.2

      have hyU : y ∈ U :=
        hball
          (lt_of_lt_of_le hyn
            (min_le_right _ _))

      exact htouch y
        ⟨hyU,
          lt_of_lt_of_le hyn
            (min_le_left _ _)⟩

    · intro ht

      obtain ⟨d, hd, htouch⟩ := ht

      apply hP.2

      refine ⟨min d s, lt_min hd hs, ?_⟩

      intro y hy

      have hyn :
          dist y x < min d s :=
        hy.2

      have hyU : y ∈ U :=
        hball
          (lt_of_lt_of_le hyn
            (min_le_right _ _))

      exact htouch y
        ⟨hyU,
          lt_of_lt_of_le hyn
            (min_le_left _ _)⟩


/-- Oscillation transforms linearly under
    positive amplitude scaling. -/
theorem scaledField_oscLE
    (Ω : Set Plane)
    (u : ScalarField)
    (a : Plane)
    (r c b M : ℝ)
    (hc : 0 ≤ c)
    (hu : OscLE u Ω M) :
    OscLE (scaledField a r c b u)
      ((affinePoint a r) ⁻¹' Ω)
      (c*M) := by

  intro x hx y hy

  have hxΩ : affinePoint a r x ∈ Ω :=
    hx

  have hyΩ : affinePoint a r y ∈ Ω :=
    hy

  have h :=
    hu (affinePoint a r x) hxΩ
      (affinePoint a r y) hyΩ

  change
    |c*u (affinePoint a r x)+b -
      (c*u (affinePoint a r y)+b)| ≤ c*M

  rw [show
    c*u (affinePoint a r x)+b -
      (c*u (affinePoint a r y)+b) =
    c*(u (affinePoint a r x) -
      u (affinePoint a r y)) by ring]

  rw [abs_mul, abs_of_nonneg hc]

  exact mul_le_mul_of_nonneg_left h hc


/-- Oscillation normalization on a ball. -/
theorem rescale_ball_oscLE
    (u : ScalarField)
    (a : Plane)
    (r c b M : ℝ)
    (hr : 0 < r)
    (hc : 0 ≤ c)
    (hu : OscLE u
      (Metric.ball a r) M) :
    OscLE (scaledField a r c b u)
      (B 1) (c*M) := by

  have h :=
    scaledField_oscLE
      (Metric.ball a r)
      u a r c b M hc hu

  rw [affinePoint_preimage_ball a r hr] at h

  exact h


#print axioms affinePoint_continuous
#print axioms scaledField_infinityHarmonic
#print axioms infinityHarmonic_rescale_ball
#print axioms infinityHarmonic_restrict
#print axioms scaledField_oscLE
#print axioms rescale_ball_oscLE

end PlanarC43

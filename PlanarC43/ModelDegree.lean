import PlanarC43.DegreeContinuity

noncomputable section

open Set

namespace PlanarC43

/-- Reflection in the second Euclidean coordinate. -/
def planeReflection (x : Plane) : Plane :=
  x 0 • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Plane) -
  x 1 • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : Plane)


theorem plane_reflection_coord_zero
    (x : Plane) :
    planeReflection x 0 = x 0 := by

  simp [planeReflection, EuclideanSpace.single_apply]


theorem plane_reflection_coord_one
    (x : Plane) :
    planeReflection x 1 = -(x 1) := by

  simp [planeReflection, EuclideanSpace.single_apply]


theorem plane_reflection_continuous :
    Continuous planeReflection := by

  unfold planeReflection

  exact
    ((plane_coordinate_continuous 0).smul
      continuous_const).sub
      ((plane_coordinate_continuous 1).smul
        continuous_const)


/-- The model slope has the same sign as its argument. -/
theorem aronsson_slope_mul_pos
    (s : ℝ)
    (hs : s ≠ 0) :
    0 < s * aronssonSlope s := by

  have hft : 0 < fourThirds := by
    norm_num [fourThirds]

  rcases lt_or_gt_of_ne hs with h | h

  · have hn : 0 < -s := by
      linarith

    have hp : 0 < (-s) ^ third :=
      Real.rpow_pos_of_pos hn _

    have hsn : aronssonSlope s < 0 := by

      unfold aronssonSlope

      rw [max_eq_right h.le,
        max_eq_left hn.le,
        Real.zero_rpow (by norm_num [third]),
        zero_sub]

      exact mul_neg_of_pos_of_neg hft (by linarith)

    exact mul_pos_of_neg_of_neg h hsn

  · rw [aronssonSlope_of_nonneg s h.le]

    exact
      mul_pos h
        (mul_pos hft (Real.rpow_pos_of_pos h _))


/-- A convex combination of the model slope and
    the identity cannot vanish away from zero. -/
theorem aronsson_slope_blend_nonzero
    (t s : ℝ)
    (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1)
    (hs : s ≠ 0) :
    (1 - t) * aronssonSlope s + t * s ≠ 0 := by

  intro hz

  have hp := aronsson_slope_mul_pos s hs

  have hsq : 0 < s * s :=
    mul_self_pos.mpr hs

  by_cases htz : t = 0

  · simp [htz] at hz

    rw [hz, mul_zero] at hp

    exact (lt_irrefl 0) hp

  · have htp : 0 < t :=
      lt_of_le_of_ne ht0 (Ne.symm htz)

    have hA :
        0 ≤ (1 - t) * (s * aronssonSlope s) :=
      mul_nonneg (sub_nonneg.mpr ht1) hp.le

    have hB : 0 < t * (s * s) :=
      mul_pos htp hsq

    have heq :
        s * ((1 - t) * aronssonSlope s + t * s) =
          (1 - t) * (s * aronssonSlope s) +
            t * (s * s) := by ring

    rw [hz, mul_zero] at heq

    linarith


/-- Interpolation from the Aronsson gradient
    to the linear reflection. -/
def modelReflectionHomotopy
    (t : ℝ)
    (x : Plane) : Plane :=
  (1 - t) • grad Aronsson x +
    t • planeReflection x


theorem model_reflection_homotopy_zero :
    modelReflectionHomotopy 0 = grad Aronsson := by

  funext x

  simp [modelReflectionHomotopy]


theorem model_reflection_homotopy_one :
    modelReflectionHomotopy 1 = planeReflection := by

  funext x

  simp [modelReflectionHomotopy]


theorem model_reflection_homotopy_coord_zero
    (t : ℝ)
    (x : Plane) :
    modelReflectionHomotopy t x 0 =
      (1 - t) * aronssonSlope (x 0) + t * x 0 := by

  simp [modelReflectionHomotopy,
    aronsson_gradient_coord_zero,
    plane_reflection_coord_zero]


theorem model_reflection_homotopy_coord_one
    (t : ℝ)
    (x : Plane) :
    modelReflectionHomotopy t x 1 =
      -((1 - t) * aronssonSlope (x 1) + t * x 1) := by

  simp [modelReflectionHomotopy,
    aronsson_gradient_coord_one,
    plane_reflection_coord_one] <;> ring


/-- The interpolation has no nonzero critical point. -/
theorem model_reflection_homotopy_nonzero
    (t : ℝ)
    (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1)
    (x : Plane)
    (hx : x ≠ 0) :
    modelReflectionHomotopy t x ≠ 0 := by

  intro hz

  have h0 :
      (1 - t) * aronssonSlope (x 0) + t * x 0 = 0 := by

    have h :=
      congrArg (fun p : Plane => p 0) hz

    change modelReflectionHomotopy t x 0 =
      (0 : Plane) 0 at h

    rw [model_reflection_homotopy_coord_zero] at h

    simpa using h

  have h1 :
      (1 - t) * aronssonSlope (x 1) + t * x 1 = 0 := by

    have h :=
      congrArg (fun p : Plane => p 1) hz

    change modelReflectionHomotopy t x 1 =
      (0 : Plane) 1 at h

    rw [model_reflection_homotopy_coord_one] at h

    simp at h

    linarith

  have hx₀ : x 0 = 0 := by

    by_contra hne

    exact
      (aronsson_slope_blend_nonzero
        t (x 0) ht0 ht1 hne) h0

  have hx₁ : x 1 = 0 := by

    by_contra hne

    exact
      (aronsson_slope_blend_nonzero
        t (x 1) ht0 ht1 hne) h1

  apply hx

  ext i

  fin_cases i <;> simp [hx₀, hx₁]


theorem model_reflection_homotopy_continuous :
    Continuous
      (fun w : ℝ × Plane =>
        modelReflectionHomotopy w.1 w.2) := by

  have hT :
      Continuous (fun w : ℝ × Plane => 1 - w.1) :=
    continuous_const.sub continuous_fst

  have hA :
      Continuous (fun w : ℝ × Plane =>
        grad Aronsson w.2) :=
    model_gradient_continuous.comp continuous_snd

  have hR :
      Continuous (fun w : ℝ × Plane =>
        planeReflection w.2) :=
    plane_reflection_continuous.comp continuous_snd

  exact
    (hT.smul hA).add
      (continuous_fst.smul hR)


/-!
The following structure explicitly states the
standard topological degree results used by the paper.

It is an external mathematical input, not an axiom
and not a claim that these results have already
been formalized in Mathlib.
-/

structure PlanarDegreeTheory where

  degree : (Plane → Plane) → Plane → ℝ → ℤ

  homotopy_invariance :
    ∀ (H : ℝ → Plane → Plane)
      (a : Plane) (r : ℝ),
      0 < r →
      ContinuousOn
        (fun w : ℝ × Plane => H w.1 w.2)
        (Icc (0 : ℝ) 1 ×ˢ Metric.sphere a r) →
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        ∀ x ∈ Metric.sphere a r, H t x ≠ 0) →
      degree (H 0) a r =
        degree (H 1) a r

  reflection_normalization :
    ∀ r : ℝ, 0 < r →
      degree planeReflection 0 r = -1

  zero_index_additivity :
    ∀ (F : Plane → Plane)
      (a : Plane) (r : ℝ),
      0 < r →
      ContinuousOn F (Metric.closedBall a r) →
      (∀ x ∈ Metric.sphere a r, F x ≠ 0) →
      ∀ (S : Finset Plane),
        (∀ x : Plane,
          x ∈ S ↔ x ∈ Metric.ball a r ∧ F x = 0) →
        ∀ (ρ : Plane → ℝ),
          (∀ z ∈ S,
            0 < ρ z ∧
            Metric.closedBall z (ρ z) ⊆ Metric.ball a r ∧
            (∀ x ∈ Metric.closedBall z (ρ z),
              F x = 0 → x = z)) →
          (∀ z ∈ S, ∀ w ∈ S, z ≠ w →
            Disjoint
              (Metric.closedBall z (ρ z))
              (Metric.closedBall w (ρ w))) →
          degree F a r =
            S.sum (fun z => degree F z (ρ z))


/-- The degree of the explicit Aronsson gradient. -/
theorem aronsson_degree_minus_one
    (D : PlanarDegreeTheory) :
    D.degree (grad Aronsson) 0 (1 / 2) = -1 := by

  have h :=
    D.homotopy_invariance
      modelReflectionHomotopy
      0 (1 / 2)
      (by norm_num)
      model_reflection_homotopy_continuous.continuousOn
      (by

        intro t ht0 ht1 x hx

        apply model_reflection_homotopy_nonzero
          t ht0 ht1 x

        intro hz

        subst x

        norm_num [Metric.mem_sphere] at hx)

  rw [model_reflection_homotopy_zero,
    model_reflection_homotopy_one] at h

  exact h.trans
    (D.reflection_normalization (1 / 2) (by norm_num))


/-- The degree remains -1 under sufficiently
    small gradient perturbations. -/
theorem perturbed_gradient_degree_minus_one
    (D : PlanarDegreeTheory)
    (es : EvansSavin)
    (v : ScalarField)
    (ε : ℝ)
    (hε : ε ≤ 1 / 6)
    (hv : InfinityHarmonic (B 2) v)
    (hclose : GradClose v ε) :
    D.degree (grad v) 0 (1 / 2) = -1 := by

  have hsub :
      Metric.sphere (0 : Plane) (1 / 2) ⊆ B 2 := by

    intro x hx

    change dist x 0 = 1 / 2 at hx

    change dist x 0 < 2

    rw [hx]

    norm_num

  have hcont :
      ContinuousOn
        (fun w : ℝ × Plane =>
          modelGradientHomotopy v w.1 w.2)
        (Icc (0 : ℝ) 1 ×ˢ
          Metric.sphere (0 : Plane) (1 / 2)) := by

    apply
      (model_gradient_homotopy_continuous es v hv).mono

    intro w hw

    exact ⟨hw.1, hsub hw.2⟩

  have h :=
    D.homotopy_invariance
      (modelGradientHomotopy v)
      0 (1 / 2)
      (by norm_num)
      hcont
      (by

        intro t ht0 ht1 x hx

        have hxnorm : ‖x‖ = 1 / 2 := by

          change dist x 0 = 1 / 2 at hx

          simpa [dist_zero_right] using hx

        exact
          model_gradient_homotopy_nonzero
            v ε hε hclose t ht0 ht1 x hxnorm)

  have h0 :
      modelGradientHomotopy v 0 = grad Aronsson :=
    funext (model_gradient_homotopy_zero v)

  have h1 :
      modelGradientHomotopy v 1 = grad v :=
    funext (model_gradient_homotopy_one v)

  rw [h0, h1] at h

  exact h.symm.trans (aronsson_degree_minus_one D)


#print axioms aronsson_slope_mul_pos
#print axioms aronsson_slope_blend_nonzero
#print axioms model_reflection_homotopy_nonzero
#print axioms model_reflection_homotopy_continuous
#print axioms aronsson_degree_minus_one
#print axioms perturbed_gradient_degree_minus_one

end PlanarC43

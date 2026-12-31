import PlanarC43.DegreePreparation

noncomputable section

open Set

namespace PlanarC43

/-- A positive Hölder exponent implies continuity
    at the center of a ball. -/
theorem holder_bound_continuous_at_center
    (g : Plane → Plane)
    (a : Plane)
    (r α K : ℝ)
    (hr : 0 < r)
    (hα : 0 < α)
    (hK : 0 ≤ K)
    (hH : HolderBound g (Metric.ball a r) α K) :
    ContinuousAt g a := by

  apply Metric.continuousAt_iff.mpr

  intro ε hε

  let b : ℝ := ε / (K + 1)

  have hK1 : 0 < K + 1 := by
    linarith

  have hb : 0 < b :=
    div_pos hε hK1

  let d : ℝ := b ^ (1 / α)

  have hd : 0 < d :=
    Real.rpow_pos_of_pos hb _

  have hdpow : d ^ α = b := by

    dsimp [d]

    rw [← Real.rpow_mul hb.le]

    have he : (1 / α) * α = 1 := by
      field_simp

    rw [he, Real.rpow_one]

  have hKb : K * b < ε := by

    dsimp [b]

    calc
      K * (ε / (K + 1)) =
          (K * ε) / (K + 1) := by ring

      _ < ε := by

        apply (div_lt_iff₀ hK1).2

        nlinarith

  refine ⟨min r d, lt_min hr hd, ?_⟩

  intro y hy

  have hyr : dist y a < r :=
    lt_of_lt_of_le hy (min_le_left _ _)

  have hyd : dist y a ≤ d :=
    (lt_of_lt_of_le hy (min_le_right _ _)).le

  have hyball : y ∈ Metric.ball a r := hyr

  have haball : a ∈ Metric.ball a r :=
    Metric.mem_ball_self hr

  have hpower :
      (dist y a) ^ α ≤ b := by

    rw [← hdpow]

    exact
      Real.rpow_le_rpow
        dist_nonneg hyd hα.le

  exact
    (hH y hyball a haball).trans_lt
      ((mul_le_mul_of_nonneg_left hpower hK).trans_lt
        hKb)


/-- Evans-Savin gives continuity of the gradient
    at every point of B₂. -/
theorem infinityHarmonic_gradient_continuousOn_two
    (es : EvansSavin)
    (v : ScalarField)
    (hv : InfinityHarmonic (B 2) v) :
    ContinuousOn (grad v) (B 2) := by

  intro x hx

  have hxnorm : ‖x‖ < 2 := by

    simpa [B, Metric.mem_ball, dist_zero_right]
      using hx

  have hvc : ContinuousAt v x :=
    (hv.1 x hx).continuousAt
      (Metric.isOpen_ball.mem_nhds hx)

  obtain ⟨δ, hδ, hmod⟩ :=
    Metric.continuousAt_iff.mp hvc 1 (by norm_num)

  let R : ℝ :=
    min δ ((2 - ‖x‖) / 2)

  have hR : 0 < R :=
    lt_min hδ (by linarith)

  have hRδ : R ≤ δ :=
    min_le_left _ _

  have hRbound : R ≤ (2 - ‖x‖) / 2 :=
    min_le_right _ _

  have hsub : Metric.ball x R ⊆ B 2 := by

    intro y hy

    change dist y x < R at hy
    change dist y 0 < 2

    have ht := dist_triangle y x (0 : Plane)

    rw [dist_zero_right x] at ht

    linarith

  have hvR :
      InfinityHarmonic (Metric.ball x R) v := by

    apply infinityHarmonic_restrict

    all_goals
      first
      | exact hv
      | exact hsub
      | exact Metric.isOpen_ball
      | assumption

  have hosc :
      OscLE v (Metric.ball x R) 2 := by

    intro y hy z hz

    have hyδ : dist y x < δ :=
      lt_of_lt_of_le hy hRδ

    have hzδ : dist z x < δ :=
      lt_of_lt_of_le hz hRδ

    have h1 := hmod hyδ

    have h2 := hmod hzδ

    have ht := dist_triangle (v y) (v x) (v z)

    rw [dist_comm (v x) (v z)] at ht

    have hh : dist (v y) (v z) ≤ 2 := by
      linarith

    simpa [Real.dist_eq] using hh

  obtain ⟨C, α, hC, hα, hES⟩ :=
    evansSavin_physical_estimates es

  have hholder :=
    (hES v x R 2 hR (by norm_num) hvR hosc).2

  have hgrad : ContinuousAt (grad v) x :=
    holder_bound_continuous_at_center
      (grad v) x (R / 2) α
      (R⁻¹ * (C * 2) * R⁻¹ ^ α)
      (by positivity)
      hα
      (by positivity)
      hholder

  exact hgrad.continuousWithinAt


/-- Evaluation at either Euclidean coordinate
    is continuous. -/
theorem plane_coordinate_continuous
    (i : Fin 2) :
    Continuous (fun x : Plane => x i) := by

  apply continuous_iff_continuousAt.mpr

  intro a

  apply Metric.continuousAt_iff.mpr

  intro ε hε

  refine ⟨ε, hε, ?_⟩

  intro y hy

  have hcoord :
      |(y - a) i| ≤ ‖y - a‖ := by

    apply plane_coord_abs_le

  have hdist :
      dist (y i) (a i) ≤ dist y a := by

    rw [Real.dist_eq, dist_eq_norm]

    simpa using hcoord

  exact hdist.trans_lt hy


/-- Continuity of the explicit Aronsson gradient. -/
theorem model_gradient_continuous :
    Continuous (grad Aronsson) := by

  let e₀ : Plane :=
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

  let e₁ : Plane :=
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

  have hc₀ :
      Continuous
        (fun x : Plane => aronssonSlope (x 0)) :=
    aronssonSlope_continuous.comp
      (plane_coordinate_continuous 0)

  have hc₁ :
      Continuous
        (fun x : Plane => aronssonSlope (x 1)) :=
    aronssonSlope_continuous.comp
      (plane_coordinate_continuous 1)

  let f : Plane → Plane :=
    fun x =>
      aronssonSlope (x 0) • e₀ -
      aronssonSlope (x 1) • e₁

  have hf : Continuous f := by

    dsimp only [f]

    exact
      (hc₀.smul continuous_const).sub
        (hc₁.smul continuous_const)

  have heq : grad Aronsson = f := by

    funext x

    ext i

    fin_cases i

    · simp [f, e₀, e₁,
        aronsson_gradient_coord_zero,
        EuclideanSpace.single_apply]

    · simp [f, e₀, e₁,
        aronsson_gradient_coord_one,
        EuclideanSpace.single_apply]

  rw [heq]

  exact hf


/-- Continuity of the straight-line interpolation
    in both the time and spatial variables. -/
theorem model_gradient_homotopy_continuous
    (es : EvansSavin)
    (v : ScalarField)
    (hv : InfinityHarmonic (B 2) v) :
    ContinuousOn
      (fun w : ℝ × Plane =>
        modelGradientHomotopy v w.1 w.2)
      (Icc (0 : ℝ) 1 ×ˢ B 2) := by

  let S : Set (ℝ × Plane) :=
    Icc (0 : ℝ) 1 ×ˢ B 2

  have hmaps :
      MapsTo
        (fun w : ℝ × Plane => w.2)
        S (B 2) := by

    intro w hw

    exact hw.2

  have hV :
      ContinuousOn
        (fun w : ℝ × Plane => grad v w.2)
        S :=
    (infinityHarmonic_gradient_continuousOn_two
      es v hv).comp
        continuous_snd.continuousOn hmaps

  have hA :
      ContinuousOn
        (fun w : ℝ × Plane => grad Aronsson w.2)
        S :=
    (model_gradient_continuous.comp
      continuous_snd).continuousOn

  have hT :
      ContinuousOn
        (fun w : ℝ × Plane => w.1)
        S :=
    continuous_fst.continuousOn

  change ContinuousOn
    (fun w : ℝ × Plane =>
      modelGradientHomotopy v w.1 w.2) S

  exact hA.add (hT.smul (hV.sub hA))


#print axioms holder_bound_continuous_at_center
#print axioms infinityHarmonic_gradient_continuousOn_two
#print axioms plane_coordinate_continuous
#print axioms model_gradient_continuous
#print axioms model_gradient_homotopy_continuous

end PlanarC43

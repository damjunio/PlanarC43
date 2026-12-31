import PlanarC43.InverseComparison

noncomputable section
namespace PlanarC43

/-- Exact two-sided norm estimates for
    the Aronsson cubic inverse. -/
theorem cubicInverse_norm_bounds
    (p : Plane) :
    (27/128 : ℝ)*‖p‖^3 ≤ ‖cubicInverse p‖ ∧
    ‖cubicInverse p‖ ≤ (27/64 : ℝ)*‖p‖^3 := by

  have hF :
      ‖cubicInverse p‖^2 =
        (27/64 : ℝ)^2 *
          ((p 0)^6+(p 1)^6) := by

    rw [plane_norm_squared]

    change
      ((27/64 : ℝ)*(p 0)^3)^2 +
        (-(27/64 : ℝ)*(p 1)^3)^2 =
      (27/64 : ℝ)^2 *
        ((p 0)^6+(p 1)^6)

    ring

  have hp6 :
      (‖p‖^3)^2 =
        ((p 0)^2+(p 1)^2)^3 := by

    calc
      _ = (‖p‖^2)^3 := by ring
      _ = _ := by rw [plane_norm_squared]

  obtain ⟨hl, hu⟩ :=
    cubic_model_squared (p 0) (p 1)

  constructor

  · apply (sq_le_sq₀
      (by positivity) (norm_nonneg _)).mp

    rw [mul_pow, hp6, hF]
    exact hl

  · apply (sq_le_sq₀
      (norm_nonneg _) (by positivity)).mp

    rw [hF, mul_pow, hp6]
    exact hu


/-- Stability of cubic radial bounds
    under a sufficiently small relative error. -/
theorem radial_bounds_of_inverse_error
    (u p : Plane)
    (herr :
      ‖u-cubicInverse p‖ ≤
        (27/256 : ℝ)*‖p‖^3) :
    (27/256 : ℝ)*‖p‖^3 ≤ ‖u‖ ∧
      ‖u‖ ≤ ‖p‖^3 := by

  obtain ⟨hF_lower, hF_upper⟩ :=
    cubicInverse_norm_bounds p

  have htri_lower :
      ‖cubicInverse p‖ ≤
        ‖u-cubicInverse p‖+‖u‖ := by

    calc
      ‖cubicInverse p‖ =
          ‖(cubicInverse p-u)+u‖ := by
        rw [sub_add_cancel]

      _ ≤ ‖cubicInverse p-u‖+‖u‖ :=
        norm_add_le _ _

      _ = ‖u-cubicInverse p‖+‖u‖ := by
        rw [norm_sub_rev]

  have htri_upper :
      ‖u‖ ≤
        ‖u-cubicInverse p‖+
          ‖cubicInverse p‖ := by

    calc
      ‖u‖ =
          ‖(u-cubicInverse p)+
            cubicInverse p‖ := by
        rw [sub_add_cancel]

      _ ≤ _ := norm_add_le _ _

  constructor

  · linarith only
      [hF_lower, herr, htri_lower]

  · have hp : 0 ≤ ‖p‖^3 := by positivity

    linarith only
      [hF_upper, herr, htri_upper, hp]


/-- Exact radial estimates for the
    gradient of the Aronsson model. -/
theorem aronsson_gradient_radial
    (x : Plane) :
    (27/128 : ℝ)*‖grad Aronsson x‖^3 ≤ ‖x‖ ∧
    ‖x‖ ≤ (27/64 : ℝ)*‖grad Aronsson x‖^3 := by

  have h :=
    cubicInverse_norm_bounds (grad Aronsson x)

  rw [cubicInverse_aronsson_gradient] at h

  exact h


/-- Control of the location of the
    critical point under gradient closeness. -/
theorem critical_center_bound
    (v : ScalarField)
    (z : Plane)
    (ε : ℝ)
    (hε : 0 ≤ ε)
    (hclose : GradClose v ε)
    (hz : SingleCritical v z) :
    ‖z‖ ≤ (27/64 : ℝ)*ε^3 := by

  have hz0 : grad v z = 0 :=
    hz.2.1

  have hc : ‖grad Aronsson z‖ ≤ ε := by

    have h := hclose z hz.1

    simpa only [hz0, zero_sub, norm_neg]
      using h

  have hr := (aronsson_gradient_radial z).2

  calc
    ‖z‖ ≤
        (27/64 : ℝ)*‖grad Aronsson z‖^3 :=
      hr

    _ ≤ (27/64 : ℝ)*ε^3 := by
      gcongr


/-- The gradient of the model is small
    in a sufficiently small physical disk. -/
theorem aronsson_gradient_cutoff
    (x : Plane)
    (s : ℝ)
    (hs : 0 ≤ s)
    (hx : ‖x‖ ≤ (27/128 : ℝ)*s^3) :
    ‖grad Aronsson x‖ ≤ s := by

  have hr := (aronsson_gradient_radial x).1

  by_contra! hn

  have hp :
      s^3 < ‖grad Aronsson x‖^3 := by
    gcongr

  linarith only [hr, hx, hp]


/-- Two-sided radial growth on the
    region where the gradient is small.

    The inverse comparison has already
    been established in InverseComparison.lean. -/
theorem radial_growth_small_gradient :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (v : ScalarField) (z : Plane) (ε : ℝ),
        0 ≤ ε →
        ε ≤ ε₀ →
        GradClose v ε →
        SingleCritical v z →
        CylinderCoordinates v z →
        ∀ x ∈ B 1,
          ‖grad v x‖ ≤ Real.exp (-2) →
          (27/256 : ℝ)*‖grad v x‖^3 ≤
              ‖x-z‖ ∧
            ‖x-z‖ ≤ ‖grad v x‖^3 := by

  obtain ⟨C, hC, hInv⟩ :=
    inverse_comparison_verified

  let ε₀ : ℝ :=
    min (1/3) ((27/256 : ℝ)/C)

  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min (by norm_num) (by positivity)

  refine ⟨ε₀, hε₀, ?_⟩

  intro v z ε hε hsmall hclose hz hcoord
    x hx hcut

  have hεthird : ε ≤ 1/3 :=
    hsmall.trans (min_le_left _ _)

  have hεC :
      ε ≤ (27/256 : ℝ)/C :=
    hsmall.trans (min_le_right _ _)

  have hCε : C*ε ≤ (27/256 : ℝ) := by

    have h :=
      (le_div_iff₀ hC).mp hεC

    simpa only [mul_comm ε C] using h

  by_cases hg : grad v x = 0

  · have hxz : x = z :=
      hz.2.2 x hx hg

    rw [hg, hxz]
    norm_num

  · have hpos : 0 < ‖grad v x‖ :=
      norm_pos_iff.mpr hg

    have hi :=
      hInv v z ε hε hεthird
        hclose hz hcoord
        x hx hpos hcut

    have herr :
        ‖x-z-cubicInverse (grad v x)‖ ≤
          (27/256 : ℝ)*‖grad v x‖^3 := by

      calc
        _ ≤ C*ε*‖grad v x‖^3 := hi

        _ ≤ _ :=
          mul_le_mul_of_nonneg_right
            hCε (by positivity)

    exact radial_bounds_of_inverse_error
      (x-z) (grad v x) herr


/-- Uniform radial estimates in a fixed
    physical neighborhood of the origin. -/
theorem radial_growth_fixed_disk :
    ∃ ε₀ ρ : ℝ,
      0 < ε₀ ∧ 0 < ρ ∧ ρ < 1/4 ∧
      ∀ (v : ScalarField) (z : Plane) (ε : ℝ),
        0 ≤ ε →
        ε ≤ ε₀ →
        GradClose v ε →
        SingleCritical v z →
        CylinderCoordinates v z →
        z ∈ B ρ ∧
        ∀ x ∈ B (4*ρ),
          (27/256 : ℝ)*‖grad v x‖^3 ≤
              ‖x-z‖ ∧
            ‖x-z‖ ≤ ‖grad v x‖^3 := by

  obtain ⟨δ, hδ, hrad⟩ :=
    radial_growth_small_gradient

  let s : ℝ := Real.exp (-2)/2

  have hs : 0 < s := by
    dsimp [s]
    positivity

  let ρ : ℝ :=
    min (1/8) ((27/128 : ℝ)*s^3/8)

  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact lt_min (by norm_num) (by positivity)

  have hρ₁ : ρ ≤ 1/8 :=
    min_le_left _ _

  have hρ₂ :
      ρ ≤ (27/128 : ℝ)*s^3/8 :=
    min_le_right _ _

  let ε₀ : ℝ :=
    min δ (min s (ρ/2))

  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hδ
      (lt_min hs (by positivity))

  refine ⟨ε₀, ρ, hε₀, hρ,
    by linarith, ?_⟩

  intro v z ε hε hsmall hclose hz hcoord

  have hεδ : ε ≤ δ :=
    hsmall.trans (min_le_left _ _)

  have he :
      ε ≤ min s (ρ/2) :=
    hsmall.trans (min_le_right _ _)

  have hεs : ε ≤ s :=
    he.trans (min_le_left _ _)

  have hερ : ε ≤ ρ/2 :=
    he.trans (min_le_right _ _)

  have hεone : ε ≤ 1 := by
    linarith

  have hecube : ε^3 ≤ ε := by

    calc
      ε^3 = ε*ε^2 := by ring

      _ ≤ ε*(1 : ℝ)^2 := by
        gcongr

      _ = ε := by ring

  have hzbound :=
    critical_center_bound v z ε hε hclose hz

  constructor

  · change z ∈ Metric.ball 0 ρ

    rw [Metric.mem_ball, dist_zero_right]

    linarith only
      [hzbound, hecube, hερ, hε, hρ]

  · intro x hx

    have hxn : ‖x‖ < 4*ρ := by
      simpa only [B, Metric.mem_ball,
        dist_zero_right] using hx

    have hx₁ : x ∈ B 1 := by

      change x ∈ Metric.ball 0 1

      rw [Metric.mem_ball, dist_zero_right]

      linarith

    have hxmodel :
        ‖x‖ ≤ (27/128 : ℝ)*s^3 := by

      have hs3 : 0 ≤ s^3 := by positivity

      linarith only [hxn, hρ₂, hs3]

    have hmodel :=
      aronsson_gradient_cutoff
        x s hs.le hxmodel

    have hc := hclose x hx₁

    have hcut :
        ‖grad v x‖ ≤ Real.exp (-2) := by

      calc
        ‖grad v x‖ =
            ‖(grad v x-grad Aronsson x)+
              grad Aronsson x‖ := by
          rw [sub_add_cancel]

        _ ≤ ‖grad v x-grad Aronsson x‖+
              ‖grad Aronsson x‖ :=
          norm_add_le _ _

        _ ≤ ε+s := add_le_add hc hmodel

        _ ≤ Real.exp (-2) := by
          dsimp [s] at *
          linarith

    exact hrad v z ε hε hεδ
      hclose hz hcoord x hx₁ hcut


#print axioms cubicInverse_norm_bounds
#print axioms radial_bounds_of_inverse_error
#print axioms aronsson_gradient_radial
#print axioms critical_center_bound
#print axioms aronsson_gradient_cutoff
#print axioms radial_growth_small_gradient
#print axioms radial_growth_fixed_disk

end PlanarC43

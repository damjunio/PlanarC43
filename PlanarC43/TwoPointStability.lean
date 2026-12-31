import PlanarC43.IntrinsicNormalization

noncomputable section
open Set Filter
open scoped Topology

namespace PlanarC43

/-- Convert cubic radial control into
    a quantitative gradient bound. -/
theorem radial_gradient_at_scale
    (p : Plane)
    (d D L : ℝ)
    (hD : 0 ≤ D)
    (hL : 0 ≤ L)
    (hd : d ≤ L*D)
    (hrad : (27/256 : ℝ)*‖p‖^3 ≤ d) :
    ‖p‖ ≤
      ((256/27 : ℝ)*L)^third * D^third := by

  let K : ℝ :=
    ((256/27 : ℝ)*L)^third

  have hK : 0 ≤ K := by
    dsimp [K]
    exact Real.rpow_nonneg (by positivity) _

  have hK3 :
      K^3 = (256/27 : ℝ)*L := by

    dsimp [K]
    exact third_power_cube _ (by positivity)

  have hD3 :
      (D^third)^3 = D :=
    third_power_cube D hD

  have hKD :
      0 ≤ K*D^third :=
    mul_nonneg hK
      (Real.rpow_nonneg hD _)

  have hcube :
      ‖p‖^3 ≤ (K*D^third)^3 := by

    rw [mul_pow, hK3, hD3]

    linarith only [hd, hrad]

  change ‖p‖ ≤ K*D^third

  by_contra! hn

  have hh :
      (K*D^third)^3 < ‖p‖^3 := by
    gcongr

  linarith only [hcube, hh]


/-- The distant-pair estimate follows
    solely from the radial upper bound
    for the gradient. -/
theorem radial_distant_pair_bound
    (v : ScalarField)
    (x y z : Plane)
    (η : ℝ)
    (hη : 0 < η)
    (hfar :
      η*(dist x z/2) ≤ dist x y)
    (hx :
      (27/256 : ℝ)*‖grad v x‖^3 ≤ ‖x-z‖)
    (hy :
      (27/256 : ℝ)*‖grad v y‖^3 ≤ ‖y-z‖) :
    dist (grad v x) (grad v y) ≤
      (2*((256/27 : ℝ)*(2/η+1))^third) *
        (dist x y)^third := by

  let D : ℝ := dist x y
  let L : ℝ := 2/η+1

  have hD : 0 ≤ D :=
    dist_nonneg

  have hL : 0 ≤ L := by
    dsimp [L]
    positivity

  have hxD :
      dist x z ≤ (2/η)*D := by

    calc
      dist x z =
          (2/η)*(η*(dist x z/2)) := by
        field_simp [ne_of_gt hη] <;> ring

      _ ≤ (2/η)*D :=
        mul_le_mul_of_nonneg_left
          hfar (by positivity)

  have hxL :
      ‖x-z‖ ≤ L*D := by

    rw [← dist_eq_norm]

    dsimp [L]

    nlinarith only [hxD, hD]

  have hyD :
      dist y z ≤ D+dist x z := by

    simpa only [dist_comm y x] using
      dist_triangle y x z

  have hyL :
      ‖y-z‖ ≤ L*D := by

    rw [← dist_eq_norm]

    dsimp [L]

    nlinarith only [hxD, hyD]

  have hgx :=
    radial_gradient_at_scale
      (grad v x) ‖x-z‖ D L
      hD hL hxL hx

  have hgy :=
    radial_gradient_at_scale
      (grad v y) ‖y-z‖ D L
      hD hL hyL hy

  change
    dist (grad v x) (grad v y) ≤
      (2*((256/27 : ℝ)*L)^third)*D^third

  calc
    dist (grad v x) (grad v y) =
        ‖grad v x-grad v y‖ :=
      dist_eq_norm _ _

    _ ≤ ‖grad v x‖+‖grad v y‖ :=
      norm_sub_le _ _

    _ ≤
        ((256/27 : ℝ)*L)^third*D^third +
        ((256/27 : ℝ)*L)^third*D^third :=
      add_le_add hgx hgy

    _ = _ := by ring


/-- Uniform two-point regularity follows
    from radial growth and the nonzero-slope
    estimate.

    The constant is independent of the
    solution, center and spatial radius. -/
theorem radial_to_uniform_holder
    (hNS : NonzeroSlope) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (v : ScalarField) (z : Plane) (ρ : ℝ),
        0 < ρ →
        ρ < 1/4 →
        z ∈ B ρ →
        InfinityHarmonic (B 2) v →
        (∀ x ∈ B (4*ρ),
          DifferentiableAt ℝ v x) →
        (∀ x ∈ B (4*ρ),
          (27/256 : ℝ)*‖grad v x‖^3 ≤
            ‖x-z‖ ∧
          ‖x-z‖ ≤ ‖grad v x‖^3) →
        HolderBound (grad v) (B ρ) third K := by

  obtain ⟨η, C, hη, hηsmall, hC, hest⟩ :=
    hNS 8 1 (by norm_num) (by norm_num)

  let Kfar : ℝ :=
    2*((256/27 : ℝ)*(2/η+1))^third

  refine ⟨max C Kfar,
    lt_of_lt_of_le hC (le_max_left _ _), ?_⟩

  intro v z ρ hρ hρsmall hz hv hd hrad
  intro x hx y hy

  have hmem (a : Plane)
      (ha : a ∈ B ρ) :
      a ∈ B (4*ρ) := by

    change dist a 0 < ρ at ha
    change dist a 0 < 4*ρ
    linarith

  have hx4 : x ∈ B (4*ρ) :=
    hmem x hx

  have hy4 : y ∈ B (4*ρ) :=
    hmem y hy

  by_cases hnear :
      dist x y < η*(dist x z/2)

  · -- Nearby pairs: intrinsic normalization.

    let r : ℝ := dist x z/2

    have hr : 0 < r := by

      by_contra! hn

      have hh :
          η*r ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          hη.le hn

      have hdn : 0 ≤ dist x y :=
        dist_nonneg

      change dist x y < η*r at hnear

      linarith only [hh, hdn, hnear]

    have hrdef :
        dist x z = 2*r := by

      dsimp [r]
      ring

    have hnorm :=
      intrinsic_normalization
        v x z ρ r hρsmall hx hz
        hr hrdef hv hd hrad

    let w : ScalarField :=
      intrinsicField v x r

    have hw :
        InfinityHarmonic (B 1) w :=
      hnorm.1

    have hosc :
        OscLE w (B 1) 8 :=
      hnorm.2.1

    have hzero1 :
        (0 : Plane) ∈ B 1 := by
      simp [B]

    have hslope :
        1 ≤ ‖grad w 0‖ :=
      (hnorm.2.2 0 hzero1).1

    have hholder :
        HolderBound (grad w) (B η) third C :=
      hest w hw hosc hslope

    -- Inverse affine coordinates for y.

    let ξ : Plane :=
      affinePoint (-(r⁻¹ • x)) r⁻¹ y

    have hback :
        affinePoint x r ξ = y :=
      affinePoint_right_inverse
        x y r (ne_of_gt hr)

    have hzero :
        affinePoint x r (0 : Plane) = x := by
      simp [affinePoint]

    have hdist :
        dist x y =
          r*dist (0 : Plane) ξ := by

      have hh :=
        affinePoint_dist
          x (0 : Plane) ξ r hr

      rw [hzero, hback] at hh

      exact hh

    have hξ : ξ ∈ B η := by

      change dist ξ 0 < η

      rw [dist_comm ξ 0]

      apply (mul_lt_mul_left hr).mp

      rw [← hdist]

      change dist x y < η*r at hnear

      simpa only [mul_comm η r] using hnear

    have hzeroη :
        (0 : Plane) ∈ B η := by
      simp [B, hη]

    have hpair :=
      hholder 0 hzeroη ξ hξ

    -- Gradient scaling at the two points.

    have hd0 :
        DifferentiableAt ℝ v
          (affinePoint x r (0 : Plane)) := by

      rw [hzero]
      exact hd x hx4

    have hdξ :
        DifferentiableAt ℝ v
          (affinePoint x r ξ) := by

      rw [hback]
      exact hd y hy4

    have hg0 :
        grad w 0 =
          (r^third)⁻¹ • grad v x := by

      simpa only [w, hzero] using
        intrinsicField_gradient
          v x (0 : Plane) r hr hd0

    have hgξ :
        grad w ξ =
          (r^third)⁻¹ • grad v y := by

      simpa only [w, hback] using
        intrinsicField_gradient
          v x ξ r hr hdξ

    have hs : 0 < r^third :=
      Real.rpow_pos_of_pos hr _

    have hgrad :
        dist (grad w 0) (grad w ξ) =
          (r^third)⁻¹ *
            dist (grad v x) (grad v y) := by

      rw [hg0, hgξ]

      simp only [dist_eq_norm,
        ← smul_sub, norm_smul,
        Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hs)]

    have hpow :
        (dist x y)^third =
          r^third *
            (dist (0 : Plane) ξ)^third := by

      rw [hdist, Real.mul_rpow hr.le dist_nonneg]

    -- Exact cancellation of intrinsic powers.

    calc
      dist (grad v x) (grad v y) =
          r^third *
            dist (grad w 0) (grad w ξ) := by

        rw [hgrad, ← mul_assoc,
          mul_inv_cancel₀ (ne_of_gt hs),
          one_mul]

      _ ≤ r^third *
          (C*(dist (0 : Plane) ξ)^third) :=
        mul_le_mul_of_nonneg_left
          hpair hs.le

      _ = C*(dist x y)^third := by
        rw [hpow]
        ring

      _ ≤ (max C Kfar)*(dist x y)^third :=
        mul_le_mul_of_nonneg_right
          (le_max_left _ _)
          (Real.rpow_nonneg dist_nonneg _)

  · -- Distant pairs: radial growth.

    have hfar :
        η*(dist x z/2) ≤ dist x y :=
      le_of_not_gt hnear

    have hh :=
      radial_distant_pair_bound
        v x y z η hη hfar
        (hrad x hx4).1
        (hrad y hy4).1

    calc
      dist (grad v x) (grad v y) ≤
          Kfar*(dist x y)^third :=
        hh

      _ ≤ (max C Kfar)*(dist x y)^third :=
        mul_le_mul_of_nonneg_right
          (le_max_right _ _)
          (Real.rpow_nonneg dist_nonneg _)


#print axioms radial_gradient_at_scale
#print axioms radial_distant_pair_bound
#print axioms radial_to_uniform_holder

end PlanarC43

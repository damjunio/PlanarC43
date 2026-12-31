import PlanarC43.ViscosityScaling

noncomputable section
open Set Filter
open scoped Topology

namespace PlanarC43

/-- A uniform gradient bound gives an
    oscillation bound on the unit ball. -/
theorem oscLE_of_gradient_bound
    (w : ScalarField)
    (K : ℝ)
    (hK : 0 ≤ K)
    (hd : ∀ x ∈ B 1,
      DifferentiableAt ℝ w x)
    (hg : ∀ x ∈ B 1,
      ‖grad w x‖ ≤ K) :
    OscLE w (B 1) (2*K) := by

  have hf :
      ∀ x ∈ B 1,
        ‖fderiv ℝ w x‖ ≤ K := by

    intro x hx

    have h :=
      (hasGradientAt_iff_hasFDerivAt.mp
        (hd x hx).hasGradientAt).fderiv

    rw [h]

    change
      ‖(InnerProductSpace.toDual ℝ Plane)
        (grad w x)‖ ≤ K

    simpa only [LinearIsometryEquiv.norm_map]
      using hg x hx

  have hconv : Convex ℝ (B 1) :=
    convex_ball (0 : Plane) 1

  intro x hx y hy

  have hmv :=
    hconv.norm_image_sub_le_of_norm_fderiv_le
      hd hf hy hx

  have hxn : ‖x‖ < 1 := by
    simpa only [B, Metric.mem_ball,
      dist_zero_right] using hx

  have hyn : ‖y‖ < 1 := by
    simpa only [B, Metric.mem_ball,
      dist_zero_right] using hy

  have hdist : ‖x-y‖ ≤ 2 := by
    calc
      ‖x-y‖ ≤ ‖x‖+‖y‖ :=
        norm_sub_le _ _
      _ ≤ 2 := by linarith

  calc
    |w x-w y| =
        ‖w x-w y‖ := by
      rw [Real.norm_eq_abs]

    _ ≤ K*‖x-y‖ := hmv

    _ ≤ K*2 :=
      mul_le_mul_of_nonneg_left hdist hK

    _ = 2*K := by ring


/-- Geometry of an intrinsic ball centered
    at a noncritical point. -/
theorem intrinsic_ball_geometry
    (x z : Plane)
    (ρ r : ℝ)
    (hx : x ∈ B ρ)
    (hz : z ∈ B ρ)
    (hr : 0 < r)
    (hrdef : dist x z = 2*r) :
    ∀ y ∈ Metric.ball x r,
      y ∈ B (4*ρ) ∧
      r ≤ ‖y-z‖ ∧
      ‖y-z‖ ≤ 3*r := by

  have hxn : ‖x‖ < ρ := by
    simpa only [B, Metric.mem_ball,
      dist_zero_right] using hx

  have hzn : ‖z‖ < ρ := by
    simpa only [B, Metric.mem_ball,
      dist_zero_right] using hz

  have hxz : ‖x-z‖ = 2*r := by
    simpa only [dist_eq_norm] using hrdef

  have hrρ : r < ρ := by

    have hh := norm_sub_le x z

    rw [hxz] at hh

    linarith

  intro y hy

  have hyx : ‖y-x‖ < r := by
    simpa only [Metric.mem_ball,
      dist_eq_norm] using hy

  have hyn : ‖y‖ ≤ ‖y-x‖+‖x‖ := by

    calc
      ‖y‖ = ‖(y-x)+x‖ := by
        rw [sub_add_cancel]

      _ ≤ _ := norm_add_le _ _

  have hupper :
      ‖y-z‖ ≤ ‖y-x‖+‖x-z‖ := by

    calc
      ‖y-z‖ =
          ‖(y-x)+(x-z)‖ := by
        rw [sub_add_sub_cancel]

      _ ≤ _ := norm_add_le _ _

  have hlower :
      ‖x-z‖ ≤ ‖x-y‖+‖y-z‖ := by

    calc
      ‖x-z‖ =
          ‖(x-y)+(y-z)‖ := by
        rw [sub_add_sub_cancel]

      _ ≤ _ := norm_add_le _ _

  rw [norm_sub_rev x y] at hlower

  refine ⟨?_, ?_, ?_⟩

  · change y ∈ Metric.ball 0 (4*ρ)

    rw [Metric.mem_ball, dist_zero_right]

    linarith only [hyn, hyx, hxn, hrρ, hr]

  · linarith only [hlower, hxz, hyx]

  · linarith only [hupper, hxz, hyx]


/-- Intrinsic amplitude normalization.

    For r > 0 this equals r^(-4/3). -/
def intrinsicAmplitude (r : ℝ) : ℝ :=
  (r^third)⁻¹ * r⁻¹


/-- Intrinsically rescaled scalar field,
    normalized to vanish at the origin. -/
def intrinsicField
    (v : ScalarField)
    (x : Plane)
    (r : ℝ) : ScalarField :=
  scaledField x r
    (intrinsicAmplitude r)
    (-(intrinsicAmplitude r*v x)) v


theorem intrinsicAmplitude_pos
    (r : ℝ) (hr : 0 < r) :
    0 < intrinsicAmplitude r := by

  have hs : 0 < r^third :=
    Real.rpow_pos_of_pos hr _

  unfold intrinsicAmplitude

  exact mul_pos
    (inv_pos.mpr hs)
    (inv_pos.mpr hr)


/-- Cancellation of the spatial radius
    in the gradient transformation. -/
theorem intrinsicAmplitude_mul_radius
    (r : ℝ) (hr : 0 < r) :
    intrinsicAmplitude r*r =
      (r^third)⁻¹ := by

  unfold intrinsicAmplitude

  rw [mul_assoc,
    inv_mul_cancel₀ (ne_of_gt hr),
    mul_one]


/-- Exact intrinsic gradient scaling. -/
theorem intrinsicField_gradient
    (v : ScalarField)
    (x ξ : Plane)
    (r : ℝ)
    (hr : 0 < r)
    (hd : DifferentiableAt ℝ v
      (affinePoint x r ξ)) :
    grad (intrinsicField v x r) ξ =
      (r^third)⁻¹ •
        grad v (affinePoint x r ξ) := by

  unfold intrinsicField

  rw [scaledField_gradient
      x r (intrinsicAmplitude r)
      (-(intrinsicAmplitude r*v x))
      v ξ hd,
    intrinsicAmplitude_mul_radius r hr]


/-- Cubic scaling identity for the
    norm of the gradient. -/
theorem intrinsicField_gradient_cube
    (v : ScalarField)
    (x ξ : Plane)
    (r : ℝ)
    (hr : 0 < r)
    (hd : DifferentiableAt ℝ v
      (affinePoint x r ξ)) :
    ‖grad v (affinePoint x r ξ)‖^3 =
      r*‖grad (intrinsicField v x r) ξ‖^3 := by

  let s : ℝ := r^third

  have hs : 0 < s :=
    Real.rpow_pos_of_pos hr _

  have hs3 : s^3 = r :=
    third_power_cube r hr.le

  have hnorm :
      ‖grad (intrinsicField v x r) ξ‖ =
        s⁻¹*‖grad v (affinePoint x r ξ)‖ := by

    rw [intrinsicField_gradient v x ξ r hr hd,
      norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs)]

  have hrel :
      ‖grad v (affinePoint x r ξ)‖ =
        s*‖grad (intrinsicField v x r) ξ‖ := by

    rw [hnorm, ← mul_assoc,
      mul_inv_cancel₀ (ne_of_gt hs),
      one_mul]

  rw [hrel, mul_pow, hs3]


/-- Convert the radial cubic inequalities
    into uniform bounds after normalization. -/
theorem intrinsic_cube_bounds
    (r q d : ℝ)
    (hr : 0 < r)
    (hq : 0 ≤ q)
    (hnear : r ≤ d)
    (hfar : d ≤ 3*r)
    (hl : (27/256 : ℝ)*(r*q^3) ≤ d)
    (hu : d ≤ r*q^3) :
    1 ≤ q ∧ q ≤ 4 := by

  have hlow :
      r*1 ≤ r*q^3 := by

    rw [mul_one]

    exact hnear.trans hu

  have hq3 : 1 ≤ q^3 :=
    (mul_le_mul_left hr).mp hlow

  have hupp :
      r*((27/256 : ℝ)*q^3) ≤ r*3 := by

    calc
      _ = (27/256 : ℝ)*(r*q^3) := by
        ring

      _ ≤ d := hl

      _ ≤ 3*r := hfar

      _ = r*3 := by ring

  have hq3upper :
      (27/256 : ℝ)*q^3 ≤ 3 :=
    (mul_le_mul_left hr).mp hupp

  constructor

  · by_contra! hn

    have hlt : q^3 < (1 : ℝ)^3 := by
      gcongr

    norm_num at hlt

    linarith only [hq3, hlt]

  · by_contra! hn

    have hgt : (4 : ℝ)^3 < q^3 := by
      gcongr

    norm_num at hgt

    linarith only [hq3upper, hgt]


/-- Complete intrinsic normalization from
    uniform radial growth.

    Differentiability remains explicit:
    a bound on the totalized Lean gradient
    alone does not imply differentiability. -/
theorem intrinsic_normalization
    (v : ScalarField)
    (x z : Plane)
    (ρ r : ℝ)
    (hρ : ρ < 1/4)
    (hx : x ∈ B ρ)
    (hz : z ∈ B ρ)
    (hr : 0 < r)
    (hrdef : dist x z = 2*r)
    (hv : InfinityHarmonic (B 2) v)
    (hd : ∀ y ∈ B (4*ρ),
      DifferentiableAt ℝ v y)
    (hrad : ∀ y ∈ B (4*ρ),
      (27/256 : ℝ)*‖grad v y‖^3 ≤
        ‖y-z‖ ∧
      ‖y-z‖ ≤ ‖grad v y‖^3) :
    InfinityHarmonic (B 1)
      (intrinsicField v x r) ∧
    OscLE (intrinsicField v x r)
      (B 1) 8 ∧
    (∀ ξ ∈ B 1,
      1 ≤ ‖grad (intrinsicField v x r) ξ‖ ∧
      ‖grad (intrinsicField v x r) ξ‖ ≤ 4) := by

  have hgeometry :=
    intrinsic_ball_geometry
      x z ρ r hx hz hr hrdef

  have hsub : Metric.ball x r ⊆ B 2 := by

    intro y hy

    have hm := (hgeometry y hy).1

    have hn : ‖y‖ < 4*ρ := by
      simpa only [B, Metric.mem_ball,
        dist_zero_right] using hm

    change y ∈ Metric.ball 0 2

    rw [Metric.mem_ball, dist_zero_right]

    linarith

  have hvball :
      InfinityHarmonic (Metric.ball x r) v :=
    infinityHarmonic_restrict
      (B 2) (Metric.ball x r)
      v Metric.isOpen_ball hsub hv

  have hc :
      0 < intrinsicAmplitude r :=
    intrinsicAmplitude_pos r hr

  have hw :
      InfinityHarmonic (B 1)
        (intrinsicField v x r) := by

    unfold intrinsicField

    exact infinityHarmonic_rescale_ball
      v x r
      (intrinsicAmplitude r)
      (-(intrinsicAmplitude r*v x))
      hr hc hvball

  have hphysical (ξ : Plane)
      (hξ : ξ ∈ B 1) :
      affinePoint x r ξ ∈ Metric.ball x r := by

    have h := hξ

    rw [← affinePoint_preimage_ball x r hr]
      at h

    exact h

  have hdw :
      ∀ ξ ∈ B 1,
        DifferentiableAt ℝ
          (intrinsicField v x r) ξ := by

    intro ξ hξ

    have hm :=
      (hgeometry
        (affinePoint x r ξ)
        (hphysical ξ hξ)).1

    have hh :=
      scaledField_hasFDerivAt
        x r (intrinsicAmplitude r)
        (-(intrinsicAmplitude r*v x))
        v ξ
        (hd (affinePoint x r ξ) hm)

    exact hh.differentiableAt

  have hbounds :
      ∀ ξ ∈ B 1,
        1 ≤ ‖grad (intrinsicField v x r) ξ‖ ∧
        ‖grad (intrinsicField v x r) ξ‖ ≤ 4 := by

    intro ξ hξ

    let y : Plane :=
      affinePoint x r ξ

    have hy : y ∈ Metric.ball x r :=
      hphysical ξ hξ

    obtain ⟨hymem, hnear, hfar⟩ :=
      hgeometry y hy

    obtain ⟨hl, hu⟩ :=
      hrad y hymem

    have hd' :
        DifferentiableAt ℝ v
          (affinePoint x r ξ) :=
      hd y hymem

    have hcube :
        ‖grad v y‖^3 =
          r*‖grad (intrinsicField v x r) ξ‖^3 :=
      intrinsicField_gradient_cube
        v x ξ r hr hd'

    rw [hcube] at hl hu

    exact intrinsic_cube_bounds
      r
      ‖grad (intrinsicField v x r) ξ‖
      ‖y-z‖
      hr (norm_nonneg _)
      hnear hfar hl hu

  have hosc :
      OscLE (intrinsicField v x r)
        (B 1) 8 := by

    have h :=
      oscLE_of_gradient_bound
        (intrinsicField v x r)
        4 (by norm_num)
        hdw
        (fun ξ hξ => (hbounds ξ hξ).2)

    norm_num at h

    exact h

  exact ⟨hw, hosc, hbounds⟩


#print axioms scaledField_infinityHarmonic
#print axioms infinityHarmonic_rescale_ball
#print axioms infinityHarmonic_restrict
#print axioms oscLE_of_gradient_bound
#print axioms intrinsic_ball_geometry
#print axioms intrinsicAmplitude_pos
#print axioms intrinsicAmplitude_mul_radius
#print axioms intrinsicField_gradient
#print axioms intrinsicField_gradient_cube
#print axioms intrinsic_cube_bounds
#print axioms intrinsic_normalization

end PlanarC43

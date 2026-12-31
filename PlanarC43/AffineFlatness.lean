import PlanarC43.ScaleEndpoint

noncomputable section
open Set Filter
open scoped Topology

namespace PlanarC43

/-- The Riesz representation of the
    Frechet derivative by the gradient. -/
theorem fderiv_eq_gradient_dual
    (w : ScalarField)
    (x : Plane)
    (hd : DifferentiableAt ℝ w x) :
    fderiv ℝ w x =
      (InnerProductSpace.toDual ℝ Plane)
        (grad w x) := by

  exact
    (hasGradientAt_iff_hasFDerivAt.mp
      hd.hasGradientAt).fderiv


/-- Holder continuity of the gradient
    gives quantitative affine approximation
    on a ball centered at the origin. -/
theorem affine_remainder_of_holder
    (w : ScalarField)
    (R α H : ℝ)
    (hR : 0 < R)
    (hα : 0 ≤ α)
    (hH : 0 ≤ H)
    (hd : ∀ x ∈ B R,
      DifferentiableAt ℝ w x)
    (hholder : HolderBound
      (grad w) (B R) α H) :
    ∀ x ∈ B R,
      |w x - w 0 - (fderiv ℝ w 0) x| ≤
        (H*R^α)*‖x‖ := by

  let L : Plane →L[ℝ] ℝ :=
    fderiv ℝ w 0

  let g : ScalarField :=
    fun x => w x - L x

  have hzero : (0 : Plane) ∈ B R := by
    simp [B, hR]

  have hconv : Convex ℝ (B R) :=
    convex_ball (0 : Plane) R

  -- Differentiability of the affine remainder.

  have hgDeriv (x : Plane)
      (hx : x ∈ B R) :
      HasFDerivAt g
        (fderiv ℝ w x - L) x := by

    exact
      (hd x hx).hasFDerivAt.sub
        L.hasFDerivAt

  have hgd :
      ∀ x ∈ B R,
        DifferentiableAt ℝ g x :=
    fun x hx =>
      (hgDeriv x hx).differentiableAt

  -- Bound its derivative by the
  -- gradient oscillation.

  have hgn :
      ∀ x ∈ B R,
        ‖fderiv ℝ g x‖ ≤ H*R^α := by

    intro x hx

    have hnorm :
        ‖x‖ < R := by

      simpa only [B, Metric.mem_ball,
        dist_zero_right] using hx

    have hh :=
      hholder x hx 0 hzero

    have hh' :
        ‖grad w x - grad w 0‖ ≤
          H*‖x‖^α := by

      simpa only [dist_eq_norm,
        sub_zero] using hh

    have hpow :
        ‖x‖^α ≤ R^α :=
      Real.rpow_le_rpow
        (norm_nonneg _)
        hnorm.le hα

    rw [(hgDeriv x hx).fderiv]

    change
      ‖fderiv ℝ w x -
        fderiv ℝ w 0‖ ≤ H*R^α

    rw [fderiv_eq_gradient_dual
          w x (hd x hx),
        fderiv_eq_gradient_dual
          w 0 (hd 0 hzero)]

    calc
      _ =
        ‖(InnerProductSpace.toDual ℝ Plane)
          (grad w x-grad w 0)‖ := by

        rw [map_sub]

      _ = ‖grad w x-grad w 0‖ := by
        rw [LinearIsometryEquiv.norm_map]

      _ ≤ H*‖x‖^α := hh'

      _ ≤ H*R^α :=
        mul_le_mul_of_nonneg_left
          hpow hH

  -- Mean-value inequality on a convex ball.

  intro x hx

  have hmv :=
    hconv.norm_image_sub_le_of_norm_fderiv_le
      hgd hgn hzero hx

  calc
    |w x-w 0-(fderiv ℝ w 0) x| =
        ‖g x-g 0‖ := by

      simp only [g, L, map_zero,
        sub_zero, Real.norm_eq_abs]

      congr 1 <;> ring

    _ ≤ (H*R^α)*‖x-0‖ := hmv

    _ = (H*R^α)*‖x‖ := by
      rw [sub_zero]


/-- Select a universal small scale on which
    the Evans-Savin gradient modulus is
    sufficiently small.

    The radius is independent of w. -/
theorem affine_flatness_radius
    (H α m δ : ℝ)
    (hH : 0 < H)
    (hα : 0 < α)
    (hm : 0 < m)
    (hδ : 0 < δ) :
    ∃ r : ℝ,
      0 < r ∧
      r < 1/8 ∧
      8*r ≤ 1/4 ∧
      H*(8*r)^α ≤ δ*m/16 := by

  let t : ℝ :=
    δ*m/(16*H)

  have ht : 0 < t := by
    dsimp [t]
    positivity

  let s : ℝ :=
    t^α⁻¹

  have hs : 0 < s :=
    Real.rpow_pos_of_pos ht _

  have hsPow :
      s^α = t := by

    dsimp [s]

    exact Real.rpow_inv_rpow
      ht.le (ne_of_gt hα)

  let r : ℝ :=
    min (1/32) (s/8)

  have hr : 0 < r := by

    dsimp [r]

    exact lt_min
      (by norm_num)
      (by positivity)

  have hr₁ :
      r ≤ 1/32 :=
    min_le_left _ _

  have hr₂ :
      r ≤ s/8 :=
    min_le_right _ _

  have hrsmall :
      r < 1/8 := by
    linarith only [hr₁]

  have hrQuarter :
      8*r ≤ 1/4 := by
    linarith only [hr₁]

  have hrs :
      8*r ≤ s := by
    linarith only [hr₂]

  have hpow :
      (8*r)^α ≤ s^α :=
    Real.rpow_le_rpow
      (by positivity)
      hrs hα.le

  refine ⟨r, hr, hrsmall,
    hrQuarter, ?_⟩

  calc
    H*(8*r)^α ≤ H*s^α :=
      mul_le_mul_of_nonneg_left
        hpow hH.le

    _ = H*t := by rw [hsPow]

    _ = δ*m/16 := by

      dsimp [t]

      field_simp [ne_of_gt hH] <;> ring


/-- Quantitative affine approximation
    obtained from Evans-Savin.

    The scale depends only on the
    oscillation bound, the prescribed
    lower slope and the flatness parameter. -/
theorem uniform_affine_flatness
    (es : EvansSavin)
    (M m δ : ℝ)
    (hM : 0 < M)
    (hm : 0 < m)
    (hδ : 0 < δ) :
    ∃ r : ℝ,
      0 < r ∧
      r < 1/8 ∧
      8*r ≤ 1/4 ∧
      ∀ w : ScalarField,
        InfinityHarmonic (B 1) w →
        OscLE w (B 1) M →
        ∀ x ∈ B (8*r),
          |w x-w 0-(fderiv ℝ w 0) x| ≤
            δ*m*r/2 := by

  obtain ⟨C, α, hC, hα, hES⟩ := es

  have hCM : 0 < C*M :=
    mul_pos hC hM

  obtain ⟨r, hr, hrsmall,
    hrQuarter, hsmall⟩ :=
    affine_flatness_radius
      (C*M) α m δ
      hCM hα hm hδ

  refine ⟨r, hr, hrsmall,
    hrQuarter, ?_⟩

  intro w hw hosc

  have hregular :=
    hES w M hM.le hw hosc

  have hC1 :
      ContDiffOn ℝ 1 w (B (1/2)) :=
    hregular.1

  have hholder :
      HolderBound
        (grad w) (B (1/2)) α (C*M) :=
    hregular.2.2

  -- The smaller ball is contained in
  -- the Evans-Savin regularity region.

  have hsub :
      B (8*r) ⊆ B (1/2) := by

    intro x hx

    change dist x 0 < 8*r at hx
    change dist x 0 < 1/2

    linarith only [hx, hrQuarter]

  have hopen : IsOpen (B (1/2)) :=
    Metric.isOpen_ball

  have hd :
      ∀ x ∈ B (8*r),
        DifferentiableAt ℝ w x := by

    intro x hx

    have hAt :
        ContDiffAt ℝ 1 w x :=
      hC1.contDiffAt
        (hopen.mem_nhds (hsub hx))

    exact
      hAt.differentiableAt (by norm_num)

  have hholderSmall :
      HolderBound
        (grad w) (B (8*r)) α (C*M) := by

    intro x hx y hy

    exact hholder
      x (hsub hx) y (hsub hy)

  have hrem :=
    affine_remainder_of_holder
      w (8*r) α (C*M)
      (by positivity)
      hα.le hCM.le hd hholderSmall

  intro x hx

  have hxn :
      ‖x‖ < 8*r := by

    simpa only [B, Metric.mem_ball,
      dist_zero_right] using hx

  have hcoef :
      0 ≤ C*M*(8*r)^α :=
    mul_nonneg hCM.le
      (Real.rpow_nonneg
        (by positivity) _)

  calc
    |w x-w 0-(fderiv ℝ w 0) x| ≤
        (C*M*(8*r)^α)*‖x‖ :=
      hrem x hx

    _ ≤ (C*M*(8*r)^α)*(8*r) :=
      mul_le_mul_of_nonneg_left
        hxn.le hcoef

    _ ≤ (δ*m/16)*(8*r) :=
      mul_le_mul_of_nonneg_right
        hsmall (by positivity)

    _ = δ*m*r/2 := by ring


#print axioms fderiv_eq_gradient_dual
#print axioms affine_remainder_of_holder
#print axioms affine_flatness_radius
#print axioms uniform_affine_flatness

end PlanarC43

import PlanarC43.OrthogonalScaling
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace

namespace PlanarC43

/-- The first coordinate unit vector. -/
def firstUnit : Plane :=
  EuclideanSpace.single (0 : Fin 2) (1 : ℝ)


theorem firstUnit_norm :
    ‖firstUnit‖ = 1 := by
  simp [firstUnit]


theorem firstUnit_inner (x : Plane) :
    inner ℝ firstUnit x = x 0 := by
  simp [firstUnit, EuclideanSpace.inner_single_left]


/-- An orthogonal map aligning a nonzero
    vector with the first coordinate. -/
theorem exists_gradient_alignment
    (p : Plane)
    (hp : 0 < ‖p‖) :
    ∃ T : OrthogonalMap,
      p = ‖p‖ • T firstUnit := by

  let q : Plane :=
    ‖p‖⁻¹ • p

  have hq : ‖q‖ = 1 := by
    dsimp [q]
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ (ne_of_gt hp)]

  have heq :
      ‖firstUnit‖ = ‖q‖ :=
    firstUnit_norm.trans hq.symm

  let T : OrthogonalMap :=
    (Submodule.span ℝ
      ({firstUnit-q} : Set Plane))ᗮ.reflection

  have hT : T firstUnit = q :=
    Submodule.reflection_sub heq

  refine ⟨T, ?_⟩

  rw [hT]

  dsimp [q]

  rw [smul_smul,
    mul_inv_cancel₀ (ne_of_gt hp),
    one_smul]


/-- In the aligned coordinates, the
    linear part is the first coordinate. -/
theorem aligned_linear_part
    (w : ScalarField)
    (T : OrthogonalMap)
    (hd : DifferentiableAt ℝ w 0)
    (hT : grad w 0 =
      ‖grad w 0‖ • T firstUnit)
    (x : Plane) :
    (fderiv ℝ w 0) (T x) =
      ‖grad w 0‖ * x 0 := by

  rw [fderiv_eq_gradient_dual w 0 hd,
    InnerProductSpace.toDual_apply]

  calc
    inner ℝ (grad w 0) (T x) =
        inner ℝ
          (‖grad w 0‖ • T firstUnit)
          (T x) := by
      exact congrArg
        (fun p : Plane => inner ℝ p (T x))
        hT

    _ = ‖grad w 0‖ *
          inner ℝ (T firstUnit) (T x) := by
      rw [real_inner_smul_left]

    _ = ‖grad w 0‖ *
          inner ℝ firstUnit x := by
      rw [T.inner_map_map]

    _ = _ := by
      rw [firstUnit_inner]


/-- The square Q4 lies in the ball B8. -/
theorem square_four_subset_ball :
    Q 4 ⊆ B 8 := by

  intro x hx

  change |x 0| < 4 ∧ |x 1| < 4 at hx

  have hsq :
      ‖x‖^2 = |x 0|^2 + |x 1|^2 := by
    simpa only [Fin.sum_univ_two,
      Real.norm_eq_abs]
      using EuclideanSpace.norm_sq_eq x

  have h0 :
      |x 0|^2 < (4 : ℝ)^2 := by
    gcongr
    exact hx.1

  have h1 :
      |x 1|^2 < (4 : ℝ)^2 := by
    gcongr
    exact hx.2

  change dist x 0 < 8

  rw [dist_zero_right]

  by_contra! hn

  have hh :
      (8 : ℝ)^2 ≤ ‖x‖^2 := by
    gcongr

  linarith only [hsq, h0, h1, hh]


/-- The unit ball lies in Q1. -/
theorem unit_ball_subset_square :
    B 1 ⊆ Q 1 := by

  intro x hx

  have hxn : ‖x‖ < 1 := by
    simpa only [B, Metric.mem_ball,
      dist_zero_right] using hx

  change |x 0| < 1 ∧ |x 1| < 1

  exact ⟨
    lt_of_le_of_lt
      (plane_coord_abs_le x 0) hxn,
    lt_of_le_of_lt
      (plane_coord_abs_le x 1) hxn⟩


/-- The square is an open set. -/
theorem square_isOpen (s : ℝ) :
    IsOpen (Q s) := by

  have h0 :
      Continuous (fun x : Plane => x 0) :=
    (EuclideanSpace.proj
      (𝕜 := ℝ) (0 : Fin 2)).continuous

  have h1 :
      Continuous (fun x : Plane => x 1) :=
    (EuclideanSpace.proj
      (𝕜 := ℝ) (1 : Fin 2)).continuous

  change IsOpen
    ({x : Plane | |x 0| < s} ∩
      {x : Plane | |x 1| < s})

  exact
    (isOpen_lt h0.abs continuous_const).inter
      (isOpen_lt h1.abs continuous_const)


/-- Nonzero-slope endpoint regularity
    follows from Evans-Savin and XuFlat.

    The constants depend only on the
    oscillation and lower slope bounds. -/
theorem nonzero_from_literature_verified :
    NonzeroFromLiterature := by

  unfold NonzeroFromLiterature

  intro es xu

  obtain ⟨δ, CX, hδ, hCX, hXu⟩ := xu

  obtain ⟨CE, α, hCE, hα, hES⟩ := es

  intro M m hM hm

  -- Uniform small scale.

  obtain ⟨r, hr, hrsmall,
    hrQuarter, hFlat⟩ :=
    uniform_affine_flatness
      ⟨CE, α, hCE, hα, hES⟩
      M m δ hM hm hδ

  let K : ℝ :=
    CE*M*CX*(r⁻¹)^third

  have hK : 0 < K := by

    dsimp [K]

    exact mul_pos
      (mul_pos (mul_pos hCE hM) hCX)
      (Real.rpow_pos_of_pos
        (inv_pos.mpr hr) _)

  refine ⟨r, K, hr,
    by linarith only [hrsmall],
    hK, ?_⟩

  intro w hw hosc hslope

  -- Evans-Savin supplies differentiability
  -- and the upper bound for the slope.

  have hregular :=
    hES w M hM.le hw hosc

  have hzero :
      (0 : Plane) ∈ B (1/2) := by
    norm_num [B, Metric.mem_ball]

  have hdiff :
      ∀ x ∈ B (1/2),
        DifferentiableAt ℝ w x := by

    intro x hx

    have hAt :
        ContDiffAt ℝ 1 w x :=
      hregular.1.contDiffAt
        (Metric.isOpen_ball.mem_nhds hx)

    exact hAt.differentiableAt
      (by norm_num)

  let A : ℝ := ‖grad w 0‖

  have hA : 0 < A :=
    lt_of_lt_of_le hm hslope

  have hAupper : A ≤ CE*M :=
    hregular.2.1 0 hzero

  obtain ⟨T, hT⟩ :=
    exists_gradient_alignment
      (grad w 0) hA

  have hlinear :=
    aligned_linear_part
      w T (hdiff 0 hzero) hT

  -- Rotate and normalize the solution.

  let v : ScalarField :=
    orthogonalField T w

  let c : ℝ :=
    (r*A)⁻¹

  have hc : 0 < c :=
    inv_pos.mpr (mul_pos hr hA)

  have hcr : c*r*A = 1 := by

    dsimp [c]

    rw [mul_assoc,
      inv_mul_cancel₀
        (ne_of_gt (mul_pos hr hA))]

  let f : ScalarField :=
    scaledField 0 r c (-(c*w 0)) v

  have hv :
      InfinityHarmonic (B 1) v :=
    orthogonal_infinityHarmonic_ball
      T w 1 hw

  have hfpre :=
    scaledField_infinityHarmonic
      (B 1) v 0 r c (-(c*w 0))
      hr hc hv

  -- Every point of Q4 is mapped
  -- inside the affine-flatness ball.

  have hphysical (ξ : Plane)
      (hξ : ξ ∈ Q 4) :
      T (affinePoint 0 r ξ) ∈ B (8*r) := by

    have hξn : ‖ξ‖ < 8 := by
      simpa only [B, Metric.mem_ball,
        dist_zero_right]
        using square_four_subset_ball hξ

    change
      dist (T (affinePoint 0 r ξ)) 0 <
        8*r

    rw [dist_zero_right,
      LinearIsometryEquiv.norm_map]

    simp only [affinePoint, zero_add,
      norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]

    calc
      r*‖ξ‖ < r*8 :=
        mul_lt_mul_of_pos_left hξn hr
      _ = 8*r := by ring

  have hfsub :
      Q 4 ⊆ (affinePoint 0 r) ⁻¹' (B 1) := by

    intro ξ hξ

    have hh := hphysical ξ hξ

    have hn :
        ‖T (affinePoint 0 r ξ)‖ <
          8*r := by

      simpa only [B, Metric.mem_ball,
        dist_zero_right] using hh

    rw [LinearIsometryEquiv.norm_map]
      at hn

    change dist (affinePoint 0 r ξ) 0 < 1

    rw [dist_zero_right]

    linarith only [hn, hrQuarter]

  have hf :
      InfinityHarmonic (Q 4) f :=
    infinityHarmonic_restrict
      ((affinePoint 0 r) ⁻¹' (B 1))
      (Q 4) f
      (square_isOpen 4) hfsub hfpre

  -- Verify the precise XuFlat hypothesis.

  have hflat :
      ∀ ξ ∈ Q 4, |f ξ-ξ 0| < δ := by

    intro ξ hξ

    have hrem :=
      hFlat w hw hosc
        (T (affinePoint 0 r ξ))
        (hphysical ξ hξ)

    have hlin :
        (fderiv ℝ w 0)
          (T (affinePoint 0 r ξ)) =
        r*A*ξ 0 := by

      simp only [affinePoint, zero_add,
        map_smul, smul_eq_mul]

      rw [hlinear ξ]

      change r*(A*ξ 0) = r*A*ξ 0

      ring

    rw [hlin] at hrem

    have hid :
        f ξ-ξ 0 =
          c*(w (T (affinePoint 0 r ξ)) -
            w 0 - r*A*ξ 0) := by

      change
        c*w (T (affinePoint 0 r ξ)) +
          -(c*w 0) - ξ 0 =
        c*(w (T (affinePoint 0 r ξ)) -
          w 0-r*A*ξ 0)

      calc
        _ = c*w (T (affinePoint 0 r ξ)) -
              c*w 0 -
              (c*r*A)*ξ 0 := by
          rw [hcr, one_mul]
          ring
        _ = _ := by ring

    rw [hid, abs_mul, abs_of_pos hc]

    calc
      _ ≤ c*(δ*m*r/2) :=
        mul_le_mul_of_nonneg_left
          hrem hc.le

      _ ≤ c*(δ*A*r/2) := by
        gcongr

      _ = δ/2 := by

        calc
          _ = (c*r*A)*(δ/2) := by ring
          _ = δ/2 := by rw [hcr, one_mul]

      _ < δ := by linarith only [hδ]

  -- Apply the literature estimate.

  have hXuReg := hXu f hf hflat

  have hfHolder :
      HolderBound (grad f) (Q 1) third CX :=
    hXuReg.2.1

  -- Inverse coordinates for points of B r.

  let ξ : Plane → Plane :=
    fun x => r⁻¹ • T.symm x

  have hback (x : Plane) :
      T (affinePoint 0 r (ξ x)) = x := by

    simp only [ξ, affinePoint,
      zero_add, smul_smul,
      mul_inv_cancel₀ (ne_of_gt hr),
      one_smul,
      LinearIsometryEquiv.apply_symm_apply]

  have hmem (x : Plane)
      (hx : x ∈ B r) :
      ξ x ∈ Q 1 := by

    apply unit_ball_subset_square

    have hxn : ‖x‖ < r := by
      simpa only [B, Metric.mem_ball,
        dist_zero_right] using hx

    change dist (ξ x) 0 < 1

    rw [dist_zero_right]

    simp only [ξ, norm_smul,
      Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr),
      LinearIsometryEquiv.norm_map]

    calc
      _ < r⁻¹*r :=
        mul_lt_mul_of_pos_left
          hxn (inv_pos.mpr hr)

      _ = 1 :=
        inv_mul_cancel₀ (ne_of_gt hr)

  have hsubdiff :
      B r ⊆ B (1/2) := by

    intro x hx

    change dist x 0 < r at hx

    change dist x 0 < 1/2

    linarith only [hx, hrsmall]

  -- Exact gradient transformation.

  have hg (x : Plane)
      (hx : x ∈ B r) :
      grad f (ξ x) =
        (c*r) • T.symm (grad w x) := by

    have hdw :
        DifferentiableAt ℝ w
          (T (affinePoint 0 r (ξ x))) := by

      rw [hback x]

      exact hdiff x (hsubdiff hx)

    have hdv :
        DifferentiableAt ℝ v
          (affinePoint 0 r (ξ x)) :=
      (orthogonal_hasFDerivAt
        T w (affinePoint 0 r (ξ x))
        hdw).differentiableAt

    change
      grad
        (scaledField 0 r c (-(c*w 0)) v)
        (ξ x) =
      (c*r) • T.symm (grad w x)

    rw [scaledField_gradient
        0 r c (-(c*w 0)) v (ξ x) hdv]

    change
      (c*r) •
        grad (orthogonalField T w)
          (affinePoint 0 r (ξ x)) =
      (c*r) • T.symm (grad w x)

    rw [orthogonal_gradient
        T w (affinePoint 0 r (ξ x)) hdw,
      hback x]

  have hcrpos : 0 < c*r :=
    mul_pos hc hr

  -- Transfer the endpoint estimate.

  intro x hx y hy

  have hpair :=
    hfHolder
      (ξ x) (hmem x hx)
      (ξ y) (hmem y hy)

  have hdist :
      dist (ξ x) (ξ y) =
        r⁻¹*dist x y := by

    change
      dist (r⁻¹ • T.symm x)
        (r⁻¹ • T.symm y) =
      r⁻¹*dist x y

    calc
      _ = r⁻¹ *
          dist (T.symm x) (T.symm y) := by

        simp only [dist_eq_norm,
          ← smul_sub, norm_smul,
          Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr)]

      _ = _ := by
        rw [orthogonal_dist]

  have hgradDist :
      dist (grad f (ξ x)) (grad f (ξ y)) =
        (c*r)*dist (grad w x) (grad w y) := by

    rw [hg x hx, hg y hy]

    calc
      _ = (c*r) *
          dist (T.symm (grad w x))
            (T.symm (grad w y)) := by

        simp only [dist_eq_norm,
          ← smul_sub, norm_smul,
          Real.norm_eq_abs,
          abs_of_pos hcrpos]

      _ = _ := by
        rw [orthogonal_dist]

  have hpow :
      (dist (ξ x) (ξ y))^third =
        (r⁻¹)^third*(dist x y)^third := by

    rw [hdist, Real.mul_rpow
      (inv_nonneg.mpr hr.le) dist_nonneg]

  calc
    dist (grad w x) (grad w y) =
        A*dist (grad f (ξ x))
          (grad f (ξ y)) := by

      rw [hgradDist]

      calc
        _ = (1 : ℝ) *
            dist (grad w x) (grad w y) := by
          rw [one_mul]

        _ = _ := by
          rw [← mul_assoc,
            mul_comm A (c*r), hcr,
            one_mul]

    _ ≤ A*(CX*(dist (ξ x) (ξ y))^third) :=
      mul_le_mul_of_nonneg_left
        hpair hA.le

    _ ≤ (CE*M) *
          (CX*(dist (ξ x) (ξ y))^third) := by

      gcongr

    _ = K*(dist x y)^third := by

      rw [hpow]

      dsimp [K]

      ring


/-- Paper-level theorem with the
    nonzero-slope reduction discharged. -/
theorem paper_with_verified_nonzero
    (es : EvansSavin)
    (xu : XuFlat)
    (degree : DegreeReduction)
    (crossingProof : FirstCrossingCompactness)
    (criticalProof : CriticalFromStability)
    (speedProof : SpeedFromEndpoint) :
    MainTheorem ∧ SpeedTheorem := by

  exact paper_with_verified_scaling
    es xu nonzero_from_literature_verified
    degree crossingProof criticalProof
    speedProof


#print axioms firstUnit_norm
#print axioms firstUnit_inner
#print axioms exists_gradient_alignment
#print axioms aligned_linear_part
#print axioms square_four_subset_ball
#print axioms unit_ball_subset_square
#print axioms square_isOpen
#print axioms nonzero_from_literature_verified
#print axioms paper_with_verified_nonzero

end PlanarC43

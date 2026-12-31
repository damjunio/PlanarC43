import PlanarC43.CriticalExponent

noncomputable section
open Set Filter
open scoped Topology

namespace PlanarC43

/-- Rotation and dilation used in the
    critical-profile normalization. -/
def criticalRescale
    (T : OrthogonalMap)
    (lam c : ℝ)
    (v : ScalarField) : ScalarField :=
  scaledField 0 lam c 0 (orthogonalField T v)


/-- The physical point corresponding
    to a normalized coordinate. -/
theorem criticalRescale_point_norm
    (T : OrthogonalMap)
    (lam : ℝ)
    (hlam : 0 < lam)
    (x : Plane) :
    ‖T (affinePoint 0 lam x)‖ =
      lam*‖x‖ := by

  rw [LinearIsometryEquiv.norm_map]

  simp only [affinePoint, zero_add,
    norm_smul, Real.norm_eq_abs,
    abs_of_pos hlam]


theorem criticalRescale_maps_ball
    (T : OrthogonalMap)
    (lam R : ℝ)
    (hlam : 0 < lam)
    (x : Plane)
    (hx : x ∈ B R) :
    T (affinePoint 0 lam x) ∈ B (lam*R) := by

  have hxn : ‖x‖ < R := by
    simpa only [B, Metric.mem_ball,
      dist_zero_right] using hx

  change
    dist (T (affinePoint 0 lam x)) 0 <
      lam*R

  rw [dist_zero_right,
    criticalRescale_point_norm T lam hlam x]

  exact mul_lt_mul_of_pos_left hxn hlam


/-- The rescaled field is infinity
    harmonic on B2. -/
theorem criticalRescale_harmonic
    (T : OrthogonalMap)
    (lam c : ℝ)
    (hlam : 0 < lam)
    (hlamsmall : lam < 1/2)
    (hc : 0 < c)
    (v : ScalarField)
    (hv : InfinityHarmonic (B 1) v) :
    InfinityHarmonic (B 2)
      (criticalRescale T lam c v) := by

  have hvT :=
    orthogonal_infinityHarmonic_ball
      T v 1 hv

  have hs :=
    scaledField_infinityHarmonic
      (B 1) (orthogonalField T v)
      0 lam c 0 hlam hc hvT

  have hsub :
      B 2 ⊆
        (affinePoint 0 lam) ⁻¹' (B 1) := by

    intro x hx

    have hh :=
      criticalRescale_maps_ball
        T lam 2 hlam x hx

    have hn :
        ‖T (affinePoint 0 lam x)‖ <
          lam*2 := by

      simpa only [B, Metric.mem_ball,
        dist_zero_right] using hh

    rw [LinearIsometryEquiv.norm_map]
      at hn

    change
      dist (affinePoint 0 lam x) 0 < 1

    rw [dist_zero_right]

    linarith

  exact infinityHarmonic_restrict
    _ (B 2) _
    Metric.isOpen_ball hsub hs


/-- Exact gradient transformation. -/
theorem criticalRescale_gradient
    (T : OrthogonalMap)
    (lam c : ℝ)
    (v : ScalarField)
    (x : Plane)
    (hd : DifferentiableAt ℝ v
      (T (affinePoint 0 lam x))) :
    grad (criticalRescale T lam c v) x =
      (c*lam) • T.symm
        (grad v (T (affinePoint 0 lam x))) := by

  have hdT :
      DifferentiableAt ℝ
        (orthogonalField T v)
        (affinePoint 0 lam x) :=
    (orthogonal_hasFDerivAt
      T v (affinePoint 0 lam x)
      hd).differentiableAt

  unfold criticalRescale

  rw [scaledField_gradient
      0 lam c 0 (orthogonalField T v)
      x hdT,
    orthogonal_gradient
      T v (affinePoint 0 lam x) hd]


/-- Transfer the Holder estimate from
    normalized coordinates to physical
    coordinates. -/
theorem criticalRescale_holder_back
    (T : OrthogonalMap)
    (lam c ρ C : ℝ)
    (hlam : 0 < lam)
    (hc : 0 < c)
    (v : ScalarField)
    (hd : ∀ x ∈ B (lam*ρ),
      DifferentiableAt ℝ v x)
    (hH : HolderBound
      (grad (criticalRescale T lam c v))
      (B ρ) third C) :
    HolderBound
      (grad v) (B (lam*ρ)) third
      ((c*lam)⁻¹*C*(lam⁻¹)^third) := by

  let ζ : Plane → Plane :=
    fun x => lam⁻¹ • T.symm x

  have hback (x : Plane) :
      T (affinePoint 0 lam (ζ x)) = x := by

    simp only [ζ, affinePoint, zero_add,
      smul_smul,
      mul_inv_cancel₀ (ne_of_gt hlam),
      one_smul,
      LinearIsometryEquiv.apply_symm_apply]

  have hmem (x : Plane)
      (hx : x ∈ B (lam*ρ)) :
      ζ x ∈ B ρ := by

    have hxn : ‖x‖ < lam*ρ := by
      simpa only [B, Metric.mem_ball,
        dist_zero_right] using hx

    change dist (ζ x) 0 < ρ

    rw [dist_zero_right]

    simp only [ζ, norm_smul,
      Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hlam),
      LinearIsometryEquiv.norm_map]

    calc
      _ < lam⁻¹*(lam*ρ) :=
        mul_lt_mul_of_pos_left
          hxn (inv_pos.mpr hlam)

      _ = ρ := by
        rw [← mul_assoc,
          inv_mul_cancel₀ (ne_of_gt hlam),
          one_mul]

  have hg (x : Plane)
      (hx : x ∈ B (lam*ρ)) :
      grad (criticalRescale T lam c v)
          (ζ x) =
        (c*lam) • T.symm (grad v x) := by

    have hd' :
        DifferentiableAt ℝ v
          (T (affinePoint 0 lam (ζ x))) := by

      rw [hback x]

      exact hd x hx

    rw [criticalRescale_gradient
      T lam c v (ζ x) hd',
      hback x]

  have hclam : 0 < c*lam :=
    mul_pos hc hlam

  intro x hx y hy

  have hh :=
    hH (ζ x) (hmem x hx)
      (ζ y) (hmem y hy)

  have hdist :
      dist (ζ x) (ζ y) =
        lam⁻¹*dist x y := by

    change
      dist (lam⁻¹ • T.symm x)
        (lam⁻¹ • T.symm y) =
      lam⁻¹*dist x y

    calc
      _ = lam⁻¹ *
          dist (T.symm x) (T.symm y) := by

        simp only [dist_eq_norm,
          ← smul_sub, norm_smul,
          Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hlam)]

      _ = _ := by
        rw [orthogonal_dist]

  have hgradDist :
      dist
        (grad (criticalRescale T lam c v)
          (ζ x))
        (grad (criticalRescale T lam c v)
          (ζ y)) =
      (c*lam)*dist (grad v x) (grad v y) := by

    rw [hg x hx, hg y hy]

    calc
      _ = (c*lam) *
          dist (T.symm (grad v x))
            (T.symm (grad v y)) := by

        simp only [dist_eq_norm,
          ← smul_sub, norm_smul,
          Real.norm_eq_abs,
          abs_of_pos hclam]

      _ = _ := by
        rw [orthogonal_dist]

  have hpow :
      (dist (ζ x) (ζ y))^third =
        (lam⁻¹)^third*(dist x y)^third := by

    rw [hdist,
      Real.mul_rpow
        (inv_nonneg.mpr hlam.le)
        dist_nonneg]

  calc
    dist (grad v x) (grad v y) =
        (c*lam)⁻¹ *
          dist
            (grad (criticalRescale T lam c v)
              (ζ x))
            (grad (criticalRescale T lam c v)
              (ζ y)) := by

      rw [hgradDist, ← mul_assoc,
        inv_mul_cancel₀ (ne_of_gt hclam),
        one_mul]

    _ ≤ (c*lam)⁻¹ *
          (C*(dist (ζ x) (ζ y))^third) :=
      mul_le_mul_of_nonneg_left hh
        (inv_nonneg.mpr hclam.le)

    _ = ((c*lam)⁻¹*C*(lam⁻¹)^third) *
          (dist x y)^third := by

      rw [hpow]

      ring


/-- The locally uniform limit inherits
    the oscillation bound. -/
theorem blowup_limit_oscLE
    (D : BlowupData) :
    OscLE D.v (B 1) 2 := by

  intro x hx y hy

  by_contra! hbad

  let ε : ℝ :=
    (|D.v x-D.v y|-2)/4

  have hε : 0 < ε := by
    dsimp [ε]
    linarith

  have hxn : dist x 0 < 1 := hx
  have hyn : dist y 0 < 1 := hy

  let s : ℝ :=
    max (dist x 0) (dist y 0)

  have hs0 : 0 ≤ s :=
    le_trans dist_nonneg
      (le_max_left _ _)

  have hs1 : s < 1 :=
    max_lt hxn hyn

  let r : ℝ := (s+1)/2

  have hr : 0 < r := by
    dsimp [r]
    linarith

  have hr1 : r < 1 := by
    dsimp [r]
    linarith

  have hsr : s < r := by
    dsimp [r]
    linarith

  have hxr : x ∈ B r := by

    change dist x 0 < r

    exact lt_of_le_of_lt
      (le_max_left _ _) hsr

  have hyr : y ∈ B r := by

    change dist y 0 < r

    exact lt_of_le_of_lt
      (le_max_right _ _) hsr

  obtain ⟨N, hN⟩ :=
    D.convergence r ε hr hr1 hε

  have hxerr :=
    (hN N le_rfl x hxr).1

  have hyerr :=
    (hN N le_rfl y hyr).1

  have hosc :=
    D.seqOsc N x hx y hy

  have htri₁ :=
    dist_triangle
      (D.v x) (D.seq N x) (D.v y)

  have htri₂ :=
    dist_triangle
      (D.seq N x) (D.seq N y) (D.v y)

  rw [dist_comm (D.v x) (D.seq N x)]
    at htri₁

  simp only [dist_eq_norm, Real.norm_eq_abs]
    at htri₁ htri₂

  dsimp [ε] at hxerr hyerr

  linarith only
    [hbad, hxerr, hyerr,
      hosc, htri₁, htri₂]


/-- Evans-Savin differentiability on
    the normalized half-ball. -/
theorem differentiable_on_half_of_evansSavin
    (es : EvansSavin)
    (v : ScalarField)
    (hv : InfinityHarmonic (B 1) v)
    (hosc : OscLE v (B 1) 2) :
    ∀ x ∈ B (1/2),
      DifferentiableAt ℝ v x := by

  obtain ⟨C, α, hC, hα, hES⟩ :=
    es

  have hC1 :=
    (hES v 2 (by norm_num) hv hosc).1

  intro x hx

  have hAt : ContDiffAt ℝ 1 v x :=
    hC1.contDiffAt
      (Metric.isOpen_ball.mem_nhds hx)

  exact hAt.differentiableAt
    (by norm_num)


/-- The precise approximation property
    needed from the degree-two critical
    classification.

    Positive amplitude is sufficient:
    the sign of the Aronsson profile can
    be absorbed by interchanging axes. -/
def CriticalProfileApproximation
    (v : ScalarField) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (T : OrthogonalMap) (lam c : ℝ),
      0 < lam ∧ lam < 1/2 ∧ 0 < c ∧
      GradClose
        (criticalRescale T lam c v) ε


/-- Transfer model stability from the
    limiting profile to the sequence.

    All parameters are fixed before
    the sequence index is selected. -/
theorem critical_transfer_of_approximation
    (es : EvansSavin)
    (model : ModelStability)
    (D : BlowupData)
    (approx : CriticalProfileApproximation D.v) :
    EventuallyLocalEndpoint D := by

  obtain ⟨ε₀, ρ, C, hε₀, hρ,
    hρsmall, hC, hModel⟩ :=
    model

  obtain ⟨T, lam, c, hlam, hlamsmall,
    hc, hApprox⟩ :=
    approx (ε₀/2) (by positivity)

  have hclam : 0 < c*lam :=
    mul_pos hc hlam

  let e : ℝ :=
    ε₀/(2*(c*lam))

  have he : 0 < e := by
    dsimp [e]
    positivity

  have heScale :
      (c*lam)*e = ε₀/2 := by

    dsimp [e]

    field_simp [ne_of_gt hclam] <;> ring

  have hlam1 : lam < 1 := by
    linarith

  obtain ⟨N, hN⟩ :=
    D.convergence lam e hlam hlam1 he

  have hdv :=
    differentiable_on_half_of_evansSavin
      es D.v D.harmonic
      (blowup_limit_oscLE D)

  have hdseq (j : ℕ) :=
    differentiable_on_half_of_evansSavin
      es (D.seq j)
      (D.seqHarmonic j) (D.seqOsc j)

  let K : ℝ :=
    (c*lam)⁻¹*C*(lam⁻¹)^third

  have hK : 0 < K := by

    dsimp [K]

    exact mul_pos
      (mul_pos (inv_pos.mpr hclam) hC)
      (Real.rpow_pos_of_pos
        (inv_pos.mpr hlam) _)

  refine ⟨lam*ρ, K,
    mul_pos hlam hρ, hK, N, ?_⟩

  intro j hj

  let w : ScalarField :=
    criticalRescale T lam c (D.seq j)

  let w₀ : ScalarField :=
    criticalRescale T lam c D.v

  have hw :
      InfinityHarmonic (B 2) w :=
    criticalRescale_harmonic
      T lam c hlam hlamsmall hc
      (D.seq j) (D.seqHarmonic j)

  have hclose :
      GradClose w ε₀ := by

    intro ξ hξ

    let y : Plane :=
      T (affinePoint 0 lam ξ)

    have hy : y ∈ B lam := by

      have hh :=
        criticalRescale_maps_ball
          T lam 1 hlam ξ hξ

      simpa only [mul_one, y] using hh

    have hyhalf : y ∈ B (1/2) := by

      change dist y 0 < lam at hy

      change dist y 0 < 1/2

      exact hy.trans hlamsmall

    have herr :=
      (hN j hj y hy).2

    have hg :
        grad w ξ =
          (c*lam) • T.symm
            (grad (D.seq j) y) :=
      criticalRescale_gradient
        T lam c (D.seq j) ξ
        (hdseq j y hyhalf)

    have hg₀ :
        grad w₀ ξ =
          (c*lam) • T.symm
            (grad D.v y) :=
      criticalRescale_gradient
        T lam c D.v ξ
        (hdv y hyhalf)

    have hscaled :
        ‖grad w ξ-grad w₀ ξ‖ ≤ ε₀/2 := by

      rw [hg, hg₀,
        ← smul_sub, ← map_sub,
        norm_smul, Real.norm_eq_abs,
        abs_of_pos hclam,
        LinearIsometryEquiv.norm_map]

      calc
        _ ≤ (c*lam)*e :=
          mul_le_mul_of_nonneg_left
            herr hclam.le

        _ = ε₀/2 := heScale

    have hmodelApprox :
        ‖grad w₀ ξ-grad Aronsson ξ‖ ≤
          ε₀/2 :=
      hApprox ξ hξ

    calc
      ‖grad w ξ-grad Aronsson ξ‖ =
          ‖(grad w ξ-grad w₀ ξ) +
            (grad w₀ ξ-grad Aronsson ξ)‖ := by

        rw [sub_add_sub_cancel]

      _ ≤ ‖grad w ξ-grad w₀ ξ‖ +
            ‖grad w₀ ξ-grad Aronsson ξ‖ :=
        norm_add_le _ _

      _ ≤ ε₀ := by
        linarith only [hscaled, hmodelApprox]

  -- Invoke quantitative model stability.

  obtain ⟨z, hz, hcrit, hunique,
    hinverse, hHolder⟩ :=
    hModel w ε₀ hw hε₀.le
      le_rfl hclose

  have hrsmall : lam*ρ < 1/2 := by

    calc
      lam*ρ ≤ lam*1 :=
        mul_le_mul_of_nonneg_left
          (by linarith only [hρsmall])
          hlam.le

      _ = lam := mul_one _

      _ < 1/2 := hlamsmall

  have hd :
      ∀ x ∈ B (lam*ρ),
        DifferentiableAt ℝ (D.seq j) x := by

    intro x hx

    apply hdseq j x

    change dist x 0 < lam*ρ at hx

    change dist x 0 < 1/2

    exact hx.trans hrsmall

  exact criticalRescale_holder_back
    T lam c ρ C hlam hc
    (D.seq j) hd hHolder


/-- External critical-point classification.

    This interface deliberately separates
    the PDE classification from the
    verified exponent rigidity and transfer. -/
def CriticalClassificationInput : Prop :=
  ∀ v : ScalarField,
    InfinityHarmonic (B 1) v →
    v 0 = 0 →
    LowerGrowth v →
    grad v 0 = 0 →
    ∃ d : ℕ,
      2 ≤ d ∧
      CriticalGrowth v d ∧
      (d = 2 → CriticalProfileApproximation v)


/-- The original critical-transfer
    obligation follows from the explicit
    classification input. -/
theorem critical_from_classification_verified
    (es : EvansSavin)
    (classification : CriticalClassificationInput) :
    CriticalFromStability := by

  unfold CriticalFromStability CriticalTransfer

  intro model D hz

  obtain ⟨d, hd, hgrowth, hprofile⟩ :=
    classification D.v
      D.harmonic D.zero D.growth hz

  have hd₂ : d = 2 :=
    critical_degree_eq_two
      D.v d hd D.growth hgrowth

  exact critical_transfer_of_approximation
    es model D (hprofile hd₂)


/-- The normalized endpoint theorem,
    with the remaining PDE hypotheses
    explicitly displayed. -/
theorem endpoint_with_classification
    (es : EvansSavin)
    (xu : XuFlat)
    (degree : DegreeReduction)
    (crossing : FirstCrossingCompactness)
    (classification : CriticalClassificationInput) :
    NormalizedEndpoint := by

  have hlocal :=
    nonzero_from_literature_verified es xu

  have hmodel :=
    model_stability_verified es degree hlocal

  have hcritical :=
    (critical_from_classification_verified
      es classification) hmodel

  exact endpoint_of_compactness
    crossing hlocal hcritical


/-- Full paper-level theorem with
    critical transfer discharged
    conditionally on classification. -/
theorem paper_with_classification
    (es : EvansSavin)
    (xu : XuFlat)
    (degree : DegreeReduction)
    (crossing : FirstCrossingCompactness)
    (classification : CriticalClassificationInput)
    (speedProof : SpeedFromEndpoint) :
    MainTheorem ∧ SpeedTheorem := by

  exact paper_with_verified_nonzero
    es xu degree crossing
    (critical_from_classification_verified
      es classification)
    speedProof


#print axioms criticalRescale_point_norm
#print axioms criticalRescale_maps_ball
#print axioms criticalRescale_harmonic
#print axioms criticalRescale_gradient
#print axioms criticalRescale_holder_back
#print axioms blowup_limit_oscLE
#print axioms differentiable_on_half_of_evansSavin
#print axioms critical_transfer_of_approximation
#print axioms critical_from_classification_verified
#print axioms endpoint_with_classification
#print axioms paper_with_classification

end PlanarC43

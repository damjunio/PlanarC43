import PlanarC43.MainAssembly

noncomputable section

open Set

namespace PlanarC43

/-- A quantitative boundary gap for small gradient
    perturbations of the Aronsson solution.

    The proof uses only Evans-Savin regularity and
    the explicit cubic estimate for the model. -/
theorem boundary_gap_verified
    (es : EvansSavin)
    (v : ScalarField)
    (ε : ℝ)
    (hε : ε ≤ 1 / 6)
    (hv : InfinityHarmonic (B 2) v)
    (hclose : GradClose v ε) :
    BoundaryGap v := by

  intro x hx

  have hxB2 : x ∈ B 2 := by
    change dist x 0 < 2
    rw [dist_zero_right, hx]
    norm_num

  -- Obtain a locally bounded oscillation
  -- around the boundary point x.

  have hvc : ContinuousAt v x :=
    (hv.1 x hxB2).continuousAt
      (Metric.isOpen_ball.mem_nhds hxB2)

  obtain ⟨δ, hδ, hmod⟩ :=
    Metric.continuousAt_iff.mp hvc 1 (by norm_num)

  let R : ℝ := min δ (1 / 2)

  have hR : 0 < R :=
    lt_min hδ (by norm_num)

  have hRδ : R ≤ δ :=
    min_le_left _ _

  have hRhalf : R ≤ 1 / 2 :=
    min_le_right _ _

  have hsub : Metric.ball x R ⊆ B 2 := by

    intro y hy

    change dist y x < R at hy
    change dist y 0 < 2

    have hx' : dist x 0 = 1 := by
      simpa [dist_zero_right] using hx

    have ht := dist_triangle y x (0 : Plane)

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

  -- Apply the local Evans-Savin estimate.

  obtain ⟨C, α, hC, hα, hES⟩ :=
    evansSavin_physical_estimates es

  have hholder :=
    (hES v x R 2 hR (by norm_num) hvR hosc).2

  let K : ℝ :=
    R⁻¹ * (C * 2) * R⁻¹ ^ α

  have hK : 0 < K := by
    dsimp [K]
    positivity

  -- Suppose the boundary slope is at most one.

  by_contra! hbad

  -- Choose a nearby point y inside B₁.
  -- The choice guarantees that the Hölder error
  -- is at most 1/12.

  let b : ℝ := 1 / (12 * (K + 1))

  have hb : 0 < b := by
    dsimp [b]
    positivity

  let d : ℝ := b ^ (1 / α)

  have hd : 0 < d :=
    Real.rpow_pos_of_pos hb _

  let s : ℝ :=
    min (R / 4) (min (1 / 20) d)

  have hs : 0 < s :=
    lt_min (by positivity)
      (lt_min (by norm_num) hd)

  have hsR : s ≤ R / 4 :=
    min_le_left _ _

  have hs20 : s ≤ 1 / 20 := by

    dsimp [s]

    exact
      (min_le_right _ _).trans
        (min_le_left _ _)

  have hsd : s ≤ d := by

    dsimp [s]

    exact
      (min_le_right _ _).trans
        (min_le_right _ _)

  have hdpow : d ^ α = b := by

    dsimp [d]

    rw [← Real.rpow_mul hb.le]

    have he : (1 / α) * α = 1 := by
      field_simp

    rw [he, Real.rpow_one]

  have hKb : K * b ≤ 1 / 12 := by

    dsimp [b]

    calc
      K * (1 / (12 * (K + 1))) =
          K / (12 * (K + 1)) := by ring
      _ ≤ 1 / 12 := by

        apply (div_le_iff₀ (by positivity :
          0 < 12 * (K + 1))).2

        ring_nf

        linarith

  have herror : K * s ^ α ≤ 1 / 12 := by

    calc
      K * s ^ α ≤ K * d ^ α :=

        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hs.le hsd hα.le)
          hK.le

      _ = K * b := by rw [hdpow]

      _ ≤ 1 / 12 := hKb

  let y : Plane := (1 - s) • x

  have hnormy : ‖y‖ = 1 - s := by

    dsimp [y]

    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ 1 - s),
      hx, mul_one]

  have hdist : dist y x = s := by

    rw [dist_eq_norm]

    have heq : y - x = (-s) • x := by

      dsimp [y]

      rw [sub_smul, one_smul, neg_smul]

      abel

    rw [heq, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg hs.le, hx, mul_one]

  have hyB1 : y ∈ B 1 := by

    change dist y 0 < 1

    rw [dist_zero_right, hnormy]

    linarith

  have hyR : y ∈ Metric.ball x (R / 2) := by

    change dist y x < R / 2

    rw [hdist]

    linarith

  have hxR : x ∈ Metric.ball x (R / 2) :=
    Metric.mem_ball_self (by positivity)

  -- The gradient at y differs from that at x
  -- by at most 1/12.

  have hh := hholder y hyR x hxR

  have hnormsub : ‖y - x‖ = s := by

    rw [← dist_eq_norm]

    exact hdist

  have hgdist :
      ‖grad v y - grad v x‖ ≤ K * s ^ α := by

    simpa [K, hdist, hnormsub, dist_eq_norm]
      using hh

  have hgv : ‖grad v y‖ ≤ 13 / 12 := by

    calc
      ‖grad v y‖ =
          ‖(grad v y - grad v x) + grad v x‖ := by
        rw [sub_add_cancel]

      _ ≤ ‖grad v y - grad v x‖ + ‖grad v x‖ :=
        norm_add_le _ _

      _ ≤ 13 / 12 := by
        linarith

  -- Transfer this estimate to the Aronsson gradient.

  have haclose :
      ‖grad Aronsson y - grad v y‖ ≤ ε := by

    rw [norm_sub_rev]

    exact hclose y hyB1

  have hA : ‖grad Aronsson y‖ ≤ 5 / 4 := by

    calc
      ‖grad Aronsson y‖ =
          ‖(grad Aronsson y - grad v y) +
            grad v y‖ := by
        rw [sub_add_cancel]

      _ ≤ ‖grad Aronsson y - grad v y‖ +
          ‖grad v y‖ :=
        norm_add_le _ _

      _ ≤ 5 / 4 := by
        linarith

  -- The explicit cubic inverse now gives
  -- a contradiction to y being near the unit circle.

  have hcube :
      ‖grad Aronsson y‖ ^ 3 ≤ (5 / 4 : ℝ) ^ 3 := by

    exact pow_le_pow_left₀ (norm_nonneg _) hA 3

  have hmodel := (aronsson_gradient_radial y).2

  rw [hnormy] at hmodel

  norm_num at hcube

  linarith


#print axioms boundary_gap_verified

end PlanarC43

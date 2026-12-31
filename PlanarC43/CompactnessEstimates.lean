import PlanarC43.FirstCrossingNormalization

noncomputable section
open Set Filter
open scoped Topology

namespace PlanarC43

/-- Transfer the original Evans-Savin
    estimates to arbitrary physical balls.

    No endpoint regularity is used. -/
theorem evansSavin_physical_estimates
    (es : EvansSavin) :
    ∃ C α : ℝ,
      0 < C ∧ 0 < α ∧
      ∀ (u : ScalarField)
        (a : Plane) (R M : ℝ),
        0 < R →
        0 ≤ M →
        InfinityHarmonic
          (Metric.ball a R) u →
        OscLE u (Metric.ball a R) M →
        (∀ x ∈ Metric.ball a (R/2),
          DifferentiableAt ℝ u x ∧
          ‖grad u x‖ ≤ R⁻¹ * (C*M)) ∧
        HolderBound (grad u)
          (Metric.ball a (R/2)) α
          (R⁻¹ * (C*M) * (R⁻¹)^α) := by

  obtain ⟨C, α, hC, hα, hES⟩ := es

  refine ⟨C, α, hC, hα, ?_⟩

  intro u a R M hR hM hu hosc

  let w : ScalarField :=
    scaledField a R 1 0 u

  let a' : Plane :=
    -(R⁻¹ • a)

  have hR0 : R ≠ 0 :=
    ne_of_gt hR

  have hw :
      InfinityHarmonic (B 1) w :=
    infinityHarmonic_rescale_ball
      u a R 1 0 hR
      (by norm_num) hu

  have hwosc :
      OscLE w (B 1) M := by

    have hh :=
      rescale_ball_oscLE
        u a R 1 0 M hR
        (by norm_num) hosc

    simpa only [w, one_mul] using hh

  have hreg :=
    hES w M hM hw hwosc

  have hback :
      scaledField a' R⁻¹ 1 0 w = u := by

    funext x

    simp only [w, scaledField,
      one_smul, add_zero]

    exact congrArg u
      (affinePoint_right_inverse
        a x R hR0)

  have hmaps
      (x : Plane)
      (hx : x ∈ Metric.ball a (R/2)) :
      affinePoint a' R⁻¹ x ∈ B (1/2) :=
    inverseAffine_halfBall a x R hR hx

  have hdw
      (x : Plane)
      (hx : x ∈ Metric.ball a (R/2)) :
      DifferentiableAt ℝ w
        (affinePoint a' R⁻¹ x) := by

    have hAt :
        ContDiffAt ℝ 1 w
          (affinePoint a' R⁻¹ x) :=
      hreg.1.contDiffAt
        (Metric.isOpen_ball.mem_nhds
          (hmaps x hx))

    exact hAt.differentiableAt
      (by norm_num)

  have hd
      (x : Plane)
      (hx : x ∈ Metric.ball a (R/2)) :
      DifferentiableAt ℝ u x := by

    have hh :=
      (scaledField_hasFDerivAt
        a' R⁻¹ 1 0 w x
        (hdw x hx)).differentiableAt

    rw [hback] at hh

    exact hh

  have hg
      (x : Plane)
      (hx : x ∈ Metric.ball a (R/2)) :
      grad u x =
        R⁻¹ • grad w
          (affinePoint a' R⁻¹ x) := by

    have hh :=
      scaledField_gradient
        a' R⁻¹ 1 0 w x
        (hdw x hx)

    rw [hback, one_mul] at hh

    exact hh

  constructor

  · intro x hx

    refine ⟨hd x hx, ?_⟩

    rw [hg x hx, norm_smul,
      Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)]

    exact mul_le_mul_of_nonneg_left
      (hreg.2.1
        (affinePoint a' R⁻¹ x)
        (hmaps x hx))
      (inv_nonneg.mpr hR.le)

  · intro x hx y hy

    let ξ : Plane :=
      affinePoint a' R⁻¹ x

    let ζ : Plane :=
      affinePoint a' R⁻¹ y

    have hxy :
        dist ξ ζ = R⁻¹ * dist x y :=
      affinePoint_dist
        a' x y R⁻¹ (inv_pos.mpr hR)

    have hh :=
      hreg.2.2
        ξ (hmaps x hx)
        ζ (hmaps y hy)

    have hdist :
        dist (grad u x) (grad u y) =
          R⁻¹ * dist (grad w ξ) (grad w ζ) := by

      rw [hg x hx, hg y hy]

      simp only [ξ, ζ, dist_eq_norm,
        ← smul_sub, norm_smul,
        Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hR)]

    have hpow :
        (dist ξ ζ)^α =
          (R⁻¹)^α * (dist x y)^α := by

      rw [hxy, Real.mul_rpow
        (inv_nonneg.mpr hR.le)
        dist_nonneg]

    calc
      dist (grad u x) (grad u y) =
          R⁻¹ * dist (grad w ξ) (grad w ζ) :=
        hdist

      _ ≤ R⁻¹ * ((C*M)*(dist ξ ζ)^α) :=
        mul_le_mul_of_nonneg_left
          hh (inv_nonneg.mpr hR.le)

      _ = (R⁻¹ * (C*M) * (R⁻¹)^α) *
            (dist x y)^α := by

        rw [hpow]

        ring


/-- Uniform estimates on each compact
    sub-ball of the unit ball.

    The exponent alpha is independent
    of the compact sub-ball and solution.

    Only the constants L and K depend
    on the distance to the boundary. -/
theorem uniform_compact_ball_estimates
    (es : EvansSavin) :
    ∃ α : ℝ, 0 < α ∧
      ∀ σ : ℝ, 0 < σ → σ < 1 →
        ∃ L K : ℝ,
          0 < L ∧ 0 < K ∧
          ∀ v : ScalarField,
            InfinityHarmonic (B 1) v →
            OscLE v (B 1) 2 →
            (∀ x ∈ Metric.closedBall
                (0 : Plane) σ,
              DifferentiableAt ℝ v x ∧
              ‖grad v x‖ ≤ L) ∧
            (∀ x ∈ Metric.closedBall
                (0 : Plane) σ,
              ∀ y ∈ Metric.closedBall
                (0 : Plane) σ,
                dist (v x) (v y) ≤
                  L * dist x y) ∧
            HolderBound (grad v)
              (Metric.closedBall
                (0 : Plane) σ) α K := by

  obtain ⟨C, α, hC, hα, hphys⟩ :=
    evansSavin_physical_estimates es

  refine ⟨α, hα, ?_⟩

  intro σ hσ hσ1

  let R : ℝ :=
    (1-σ)/2

  have hR : 0 < R := by

    dsimp [R]

    linarith

  let L : ℝ :=
    R⁻¹ * (C*2)

  have hL : 0 < L := by

    dsimp [L]

    exact mul_pos
      (inv_pos.mpr hR)
      (mul_pos hC (by norm_num))

  let Knear : ℝ :=
    L * (R⁻¹)^α

  let Kfar : ℝ :=
    2*L / (R/2)^α

  let K : ℝ :=
    max Knear Kfar

  have hKnear : 0 < Knear := by

    dsimp [Knear]

    exact mul_pos hL
      (Real.rpow_pos_of_pos
        (inv_pos.mpr hR) _)

  have hK : 0 < K :=
    lt_of_lt_of_le hKnear
      (le_max_left _ _)

  refine ⟨L, K, hL, hK, ?_⟩

  intro v hv hosc

  let S : Set Plane :=
    Metric.closedBall (0 : Plane) σ

  -- Uniform local estimates centered
  -- at every point of the compact ball.

  have hlocal
      (x : Plane)
      (hx : x ∈ S) :
      (∀ z ∈ Metric.ball x (R/2),
        DifferentiableAt ℝ v z ∧
        ‖grad v z‖ ≤ L) ∧
      HolderBound (grad v)
        (Metric.ball x (R/2)) α Knear := by

    have hxn : dist x 0 ≤ σ :=
      hx

    have hsub :
        Metric.ball x R ⊆ B 1 := by

      intro z hz

      have hzx : dist z x < R :=
        hz

      have ht := dist_triangle z x 0

      change dist z 0 < 1

      dsimp [R] at hzx

      linarith only
        [hzx, hxn, ht, hσ1]

    have hvsmall :
        InfinityHarmonic
          (Metric.ball x R) v :=
      infinityHarmonic_restrict
        (B 1) (Metric.ball x R) v
        Metric.isOpen_ball hsub hv

    have hoscs :
        OscLE v (Metric.ball x R) 2 :=
      fun z hz y hy =>
        hosc z (hsub hz) y (hsub hy)

    exact hphys
      v x R 2 hR
      (by norm_num) hvsmall hoscs

  have hcenter
      (x : Plane) :
      x ∈ Metric.ball x (R/2) := by

    change dist x x < R/2

    rw [dist_self]

    linarith only [hR]

  have hd
      (x : Plane)
      (hx : x ∈ S) :
      DifferentiableAt ℝ v x :=
    ((hlocal x hx).1
      x (hcenter x)).1

  have hg
      (x : Plane)
      (hx : x ∈ S) :
      ‖grad v x‖ ≤ L :=
    ((hlocal x hx).1
      x (hcenter x)).2

  -- First conclusion:
  -- differentiability and gradient bound.

  refine ⟨?_, ?_, ?_⟩

  · intro x hx

    exact ⟨hd x hx, hg x hx⟩

  · -- Second conclusion:
    -- uniform Lipschitz estimate.

    have hconv : Convex ℝ S :=
      convex_closedBall (0 : Plane) σ

    have hfd
        (x : Plane)
        (hx : x ∈ S) :
        ‖fderiv ℝ v x‖ ≤ L := by

      rw [fderiv_eq_gradient_dual
          v x (hd x hx),
        LinearIsometryEquiv.norm_map]

      exact hg x hx

    intro x hx y hy

    have hh :=
      hconv.norm_image_sub_le_of_norm_fderiv_le
        hd hfd hy hx

    simpa only [dist_eq_norm]
      using hh

  · -- Third conclusion:
    -- uniform Holder modulus for gradients.

    intro x hx y hy

    by_cases hnear :
      dist x y < R/2

    · -- Nearby points belong to the same
      -- interior regularity ball.

      have hymem :
          y ∈ Metric.ball x (R/2) := by

        change dist y x < R/2

        rw [dist_comm y x]

        exact hnear

      have hh :=
        (hlocal x hx).2
          x (hcenter x) y hymem

      calc
        dist (grad v x) (grad v y) ≤
            Knear * (dist x y)^α :=
          hh

        _ ≤ K * (dist x y)^α :=
          mul_le_mul_of_nonneg_right
            (le_max_left _ _)
            (Real.rpow_nonneg
              dist_nonneg _)

    · -- Distant points are controlled
      -- by the uniform gradient bound.

      have hfar :
          R/2 ≤ dist x y :=
        le_of_not_gt hnear

      have hhalf : 0 < R/2 :=
        div_pos hR (by norm_num)

      have hp :
          0 < (R/2)^α :=
        Real.rpow_pos_of_pos hhalf _

      have hpow :
          (R/2)^α ≤ (dist x y)^α :=
        Real.rpow_le_rpow
          hhalf.le hfar hα.le

      have hKfar : 0 < Kfar := by

        dsimp [Kfar]

        exact div_pos
          (mul_pos (by norm_num) hL)
          hp

      have hfactor :
          Kfar * (R/2)^α = 2*L := by

        dsimp [Kfar]

        exact div_mul_cancel₀
          (2*L) (ne_of_gt hp)

      have htri :
          dist (grad v x) (grad v y) ≤
            2*L := by

        rw [dist_eq_norm]

        have hh :=
          norm_sub_le
            (grad v x) (grad v y)

        linarith only
          [hh, hg x hx, hg y hy]

      calc
        dist (grad v x) (grad v y) ≤
            2*L := htri

        _ = Kfar * (R/2)^α :=
          hfactor.symm

        _ ≤ Kfar * (dist x y)^α :=
          mul_le_mul_of_nonneg_left
            hpow hKfar.le

        _ ≤ K * (dist x y)^α :=
          mul_le_mul_of_nonneg_right
            (le_max_right _ _)
            (Real.rpow_nonneg
              dist_nonneg _)


#print axioms evansSavin_physical_estimates
#print axioms uniform_compact_ball_estimates

end PlanarC43

import PlanarC43.SpeedElementary

noncomputable section

open Set

namespace PlanarC43

/-- The main theorem restricted to normalized
    infinity-harmonic functions. -/
theorem normalized_main_data
    (main : MainTheorem) :
    ∃ H : ℝ, 0 < H ∧
      ∀ w : ScalarField, Normalized w →
        (∀ x ∈ B (1 / 2),
          DifferentiableAt ℝ w x) ∧
        GradBound w (B (1 / 2)) H ∧
        HolderBound (grad w)
          (B (1 / 2)) third H := by

  obtain ⟨H, hH, hmain⟩ := main

  refine ⟨H, hH, ?_⟩

  intro w hw

  have hh :=
    hmain w (0 : Plane) 1 1
      (by norm_num) (by norm_num)
      hw.1 hw.2

  have hcd :
      ContDiffOn ℝ 1 w (B (1 / 2)) :=
    hh.1

  have hd :
      ∀ x ∈ B (1 / 2),
        DifferentiableAt ℝ w x := by

    intro x hx

    have hwithin :
        DifferentiableWithinAt ℝ w (B (1 / 2)) x :=
      hcd.differentiableOn (by norm_num) x hx

    exact hwithin.differentiableAt
      (Metric.isOpen_ball.mem_nhds hx)

  have hbound :
      GradBound w (B (1 / 2)) H := by

    intro x hx

    simpa using hh.2.1 x hx

  have hholder :
      HolderBound (grad w)
        (B (1 / 2)) third H := by

    intro x hx y hy

    simpa using hh.2.2 x hx y hy

  exact ⟨hd, hbound, hholder⟩


/-- The cube-root identity for a nonnegative
    real number. -/
theorem speed_cube_third
    (s : ℝ) (hs : 0 ≤ s) :
    (s^3)^third = s := by

  calc
    (s^3)^third =
      (s ^ (3 : ℝ)) ^ third := by

        norm_num

    _ = s ^ (3 * third) :=

      (Real.rpow_mul hs _ _).symm

    _ = s := by

      have h : (3 : ℝ) * third = 1 := by

        norm_num [third]

      rw [h, Real.rpow_one]


/-- Uniform intrinsic affine flatness at a point
    having nonzero gradient.

    The radius is chosen at the sharp cubic scale. -/
theorem intrinsic_speed_flatness_from_main
    (main : MainTheorem)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ w : ScalarField, Normalized w →
        ∀ a : ℝ, a = ‖grad w 0‖ → 0 < a →
          ∀ r : ℝ, r = (a / K)^3 →
            0 < r ∧
            8 * r ≤ 1 / 2 ∧
            (∀ x ∈ B (1 / 2),
              DifferentiableAt ℝ w x) ∧
            ∀ x ∈ B (8 * r),
              |w x - w 0 - (fderiv ℝ w 0) x| <
                δ * a * r := by

  obtain ⟨H, hH, hdata⟩ :=
    normalized_main_data main

  let K : ℝ :=
    4 * H + 32 * H / δ + 1

  have hK : 0 < K := by

    dsimp [K]
    positivity

  have hdivnonneg :
      0 ≤ 32 * H / δ := by

    positivity

  have hK4 : 4 * H ≤ K := by

    dsimp [K]
    linarith

  have hK32 :
      32 * H / δ ≤ K := by

    dsimp [K]
    linarith

  have hK32' : 32 * H ≤ K * δ :=
    (div_le_iff₀ hδ).mp hK32

  have hratio :
      16 * H / K ≤ δ / 2 := by

    apply (div_le_iff₀ hK).mpr

    nlinarith [hK32']

  refine ⟨K, hK, ?_⟩

  intro w hw a haeq ha r hreq

  obtain ⟨hd, hbound, hholder⟩ :=
    hdata w hw

  have hzero : (0 : Plane) ∈ B (1 / 2) := by

    norm_num [B, Metric.mem_ball]

  have haH : a ≤ H := by

    rw [haeq]

    exact hbound 0 hzero

  have hqpos : 0 < a / K :=
    div_pos ha hK

  have hq :
      a / K ≤ 1 / 4 := by

    apply (div_le_iff₀ hK).mpr

    linarith

  have hr : 0 < r := by

    rw [hreq]

    positivity

  have hrle : r ≤ (1 / 4 : ℝ)^3 := by

    rw [hreq]

    exact pow_le_pow_left₀ hqpos.le hq 3

  have h8 : 8 * r ≤ 1 / 2 := by

    norm_num at hrle

    linarith

  have hsub :
      B (8 * r) ⊆ B (1 / 2) :=
    Metric.ball_subset_ball h8

  have hdsmall :
      ∀ x ∈ B (8 * r),
        DifferentiableAt ℝ w x := by

    intro x hx

    exact hd x (hsub hx)

  have hholdersmall :
      HolderBound (grad w)
        (B (8 * r)) third H := by

    intro x hx y hy

    exact hholder x (hsub hx) y (hsub hy)

  have h8cube :
      8 * r = (2 * (a / K))^3 := by

    rw [hreq]

    ring

  have h8third :
      (8 * r)^third = 2 * (a / K) := by

    rw [h8cube]

    exact speed_cube_third _
      (by positivity)

  refine ⟨hr, h8, hd, ?_⟩

  intro x hx

  have hrem :=
    affine_remainder_of_holder
      w (8 * r) third H
      (by positivity)
      (by norm_num [third])
      hH.le hdsmall hholdersmall x hx

  have hxn : ‖x‖ < 8 * r := by

    simpa [B, Metric.mem_ball, dist_zero_right]
      using hx

  calc
    |w x - w 0 - (fderiv ℝ w 0) x| ≤
        H * (8 * r)^third * ‖x‖ :=
      hrem

    _ ≤ H * (8 * r)^third * (8 * r) :=

      mul_le_mul_of_nonneg_left hxn.le
        (by positivity)

    _ = (16 * H / K) * (a * r) := by

      rw [h8third]

      ring

    _ ≤ (δ / 2) * (a * r) :=

      mul_le_mul_of_nonneg_right hratio
        (mul_nonneg ha.le hr.le)

    _ < δ * a * r := by

      calc
        (δ / 2) * (a * r) <
            δ * (a * r) :=
          mul_lt_mul_of_pos_right
            (by linarith) (mul_pos ha hr)
        _ = δ * a * r := by ring


#print axioms normalized_main_data
#print axioms speed_cube_third
#print axioms intrinsic_speed_flatness_from_main

-- Ingredients for applying Xu's flatness estimate.
#print XuFlat
#print OscLE
#check infinityHarmonic_restrict
#check infinityHarmonic_rescale_ball
#check affinePoint_preimage_ball
#check affinePoint_dist
#check affinePoint_left_inverse
#check affinePoint_right_inverse

end PlanarC43

import PlanarC43.BoundaryGap

noncomputable section

namespace PlanarC43

/-- A lower bound for the model gradient
    on the circle of radius one half. -/
theorem model_gradient_half_circle_lower
    (x : Plane)
    (hx : ‖x‖ = 1 / 2) :
    1 < ‖grad Aronsson x‖ := by

  by_contra! h

  have hc :
      ‖grad Aronsson x‖ ^ 3 ≤ (1 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg _) h 3

  have hm := (aronsson_gradient_radial x).2

  rw [hx] at hm

  norm_num at hc

  linarith


/-- All critical points of a sufficiently close
    perturbation lie inside the half disk. -/
theorem critical_points_in_half_ball
    (v : ScalarField)
    (ε : ℝ)
    (hε : ε ≤ 1 / 6)
    (hclose : GradClose v ε)
    (x : Plane)
    (hx : x ∈ B 1)
    (hc : Critical v x) :
    x ∈ B (1 / 2) := by

  have h := hclose x hx

  change grad v x = 0 at hc

  rw [hc, zero_sub, norm_neg] at h

  have hA : ‖grad Aronsson x‖ ≤ 1 / 6 :=
    h.trans hε

  have hcube :
      ‖grad Aronsson x‖ ^ 3 ≤ (1 / 6 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg _) hA 3

  have hm := (aronsson_gradient_radial x).2

  change dist x 0 < 1 / 2

  rw [dist_zero_right]

  norm_num at hcube

  linarith


/-- The straight-line gradient interpolation. -/
def modelGradientHomotopy
    (v : ScalarField)
    (t : ℝ)
    (x : Plane) : Plane :=
  grad Aronsson x +
    t • (grad v x - grad Aronsson x)


theorem model_gradient_homotopy_zero
    (v : ScalarField)
    (x : Plane) :
    modelGradientHomotopy v 0 x =
      grad Aronsson x := by

  simp [modelGradientHomotopy]


theorem model_gradient_homotopy_one
    (v : ScalarField)
    (x : Plane) :
    modelGradientHomotopy v 1 x =
      grad v x := by

  simp only [modelGradientHomotopy, one_smul]

  abel


/-- Quantitative nonvanishing of the interpolation
    on the circle of radius one half. -/
theorem model_gradient_homotopy_gap
    (v : ScalarField)
    (ε : ℝ)
    (hε : ε ≤ 1 / 6)
    (hclose : GradClose v ε)
    (t : ℝ)
    (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1)
    (x : Plane)
    (hx : ‖x‖ = 1 / 2) :
    5 / 6 < ‖modelGradientHomotopy v t x‖ := by

  have hxB1 : x ∈ B 1 := by

    change dist x 0 < 1

    rw [dist_zero_right, hx]

    norm_num

  have hcl := hclose x hxB1

  have ht : |t| ≤ 1 := by

    rw [abs_of_nonneg ht0]

    exact ht1

  have herror :
      ‖t • (grad v x - grad Aronsson x)‖ ≤
        1 / 6 := by

    rw [norm_smul, Real.norm_eq_abs]

    calc
      |t| * ‖grad v x - grad Aronsson x‖ ≤
          1 * ‖grad v x - grad Aronsson x‖ :=
        mul_le_mul_of_nonneg_right
          ht (norm_nonneg _)

      _ = ‖grad v x - grad Aronsson x‖ :=
        one_mul _

      _ ≤ ε := hcl

      _ ≤ 1 / 6 := hε

  have heq :
      grad Aronsson x =
        modelGradientHomotopy v t x -
          t • (grad v x - grad Aronsson x) := by

    simp [modelGradientHomotopy]

  have htri :
      ‖grad Aronsson x‖ ≤
        ‖modelGradientHomotopy v t x‖ +
        ‖t • (grad v x - grad Aronsson x)‖ := by

    calc
      ‖grad Aronsson x‖ =
          ‖modelGradientHomotopy v t x -
            t • (grad v x - grad Aronsson x)‖ :=
        congrArg (fun p : Plane => ‖p‖) heq

      _ ≤ ‖modelGradientHomotopy v t x‖ +
          ‖t • (grad v x - grad Aronsson x)‖ :=
        norm_sub_le _ _

  have hmodel :=
    model_gradient_half_circle_lower x hx

  linarith


/-- The interpolation has no zero on the circle. -/
theorem model_gradient_homotopy_nonzero
    (v : ScalarField)
    (ε : ℝ)
    (hε : ε ≤ 1 / 6)
    (hclose : GradClose v ε)
    (t : ℝ)
    (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1)
    (x : Plane)
    (hx : ‖x‖ = 1 / 2) :
    modelGradientHomotopy v t x ≠ 0 := by

  intro hz

  have hg :=
    model_gradient_homotopy_gap
      v ε hε hclose t ht0 ht1 x hx

  rw [hz, norm_zero] at hg

  norm_num at hg


/-- Arithmetic of the local degrees:
    if all local indices are 1-d, with d ≥ 2,
    then a total index of -1 forces exactly
    one point, of degree two. -/
theorem critical_index_sum_unique
    (S : Finset Plane)
    (d : Plane → ℕ)
    (hd : ∀ z ∈ S, 2 ≤ d z)
    (hsum :
      S.sum (fun z => (1 : ℤ) - (d z : ℤ)) =
        -1) :
    ∃ z : Plane, S = {z} ∧ d z = 2 := by

  classical

  have hle :
      S.sum (fun z => (1 : ℤ) - (d z : ℤ)) ≤
        S.sum (fun _ => (-1 : ℤ)) := by

    apply Finset.sum_le_sum

    intro z hz

    have hdz : (2 : ℤ) ≤ (d z : ℤ) := by
      exact_mod_cast hd z hz

    omega

  have hconst :
      S.sum (fun _ : Plane => (-1 : ℤ)) =
        -(S.card : ℤ) := by

    simp [nsmul_eq_mul]

  rw [hsum, hconst] at hle

  have hc_le : S.card ≤ 1 := by

    omega

  have hc_pos : 0 < S.card := by

    by_contra! h

    have hS : S = ∅ :=
      Finset.card_eq_zero.mp (by omega)

    simp [hS] at hsum

  have hc : S.card = 1 := by

    omega

  obtain ⟨z, hz⟩ :=
    Finset.card_eq_one.mp hc

  refine ⟨z, hz, ?_⟩

  rw [hz] at hsum

  simp at hsum

  omega


/-- Convert the integer index calculation into
    uniqueness of the critical point. -/
theorem singleCritical_of_index_sum
    (v : ScalarField)
    (S : Finset Plane)
    (d : Plane → ℕ)
    (hmem :
      ∀ x : Plane,
        x ∈ S ↔ x ∈ B 1 ∧ Critical v x)
    (hd : ∀ z ∈ S, 2 ≤ d z)
    (hsum :
      S.sum (fun z => (1 : ℤ) - (d z : ℤ)) =
        -1) :
    ∃ z : Plane, SingleCritical v z ∧ d z = 2 := by

  classical

  obtain ⟨z, hS, hd2⟩ :=
    critical_index_sum_unique S d hd hsum

  have hz : z ∈ S := by

    rw [hS]

    simp

  have hz' := (hmem z).mp hz

  refine ⟨z, ⟨hz'.1, hz'.2, ?_⟩, hd2⟩

  intro x hx hcrit

  have hxS : x ∈ S :=
    (hmem x).mpr ⟨hx, hcrit⟩

  simpa [hS] using hxS


#print axioms model_gradient_half_circle_lower
#print axioms critical_points_in_half_ball
#print axioms model_gradient_homotopy_gap
#print axioms model_gradient_homotopy_nonzero
#print axioms critical_index_sum_unique
#print axioms singleCritical_of_index_sum

end PlanarC43

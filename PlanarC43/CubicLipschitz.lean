import PlanarC43.AronssonSupport

noncomputable section
namespace PlanarC43

/-- Quantitative Lipschitz estimate for the
    scalar cubic function. -/
theorem scalar_cube_lipschitz
    (a b R : ℝ)
    (ha : |a| ≤ R)
    (hb : |b| ≤ R) :
    |a^3-b^3| ≤ 3*R^2*|a-b| := by

  have ha₂ : a^2 ≤ R^2 := by
    rw [← sq_abs a]
    gcongr

  have hb₂ : b^2 ≤ R^2 := by
    rw [← sq_abs b]
    gcongr

  have hab : a*b ≤ R^2 := by
    nlinarith [sq_nonneg (a-b)]

  have hpos : 0 ≤ a^2+a*b+b^2 := by
    nlinarith [sq_nonneg (a+b),
      sq_nonneg a, sq_nonneg b]

  have hfactor :
      |a^2+a*b+b^2| ≤ 3*R^2 := by
    rw [abs_of_nonneg hpos]
    linarith

  rw [show a^3-b^3 =
    (a-b)*(a^2+a*b+b^2) by ring,
    abs_mul]

  calc
    _ ≤ |a-b| *(3*R^2) :=
      mul_le_mul_of_nonneg_left
        hfactor (abs_nonneg _)
    _ = _ := by ring


/-- Squared Euclidean norm in coordinates. -/
theorem plane_norm_squared (p : Plane) :
    ‖p‖^2 = (p 0)^2+(p 1)^2 := by

  rw [PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_two]

  simp only [Real.norm_eq_abs, sq_abs]


/-- Every coordinate is bounded by the
    Euclidean norm. -/
theorem plane_coord_abs_le
    (p : Plane) (i : Fin 2) :
    |p i| ≤ ‖p‖ := by

  simpa only [Real.norm_eq_abs] using
    PiLp.norm_apply_le p i


/-- Coordinatewise Lipschitz estimate
    for the Aronsson inverse. -/
theorem cubicInverse_coord_lipschitz
    (p q : Plane) (R : ℝ)
    (hp : ‖p‖ ≤ R)
    (hq : ‖q‖ ≤ R)
    (i : Fin 2) :
    |(cubicInverse p) i -
      (cubicInverse q) i| ≤
      (81/64 : ℝ)*R^2*|p i-q i| := by

  have h :=
    scalar_cube_lipschitz
      (p i) (q i) R
      (le_trans (plane_coord_abs_le p i) hp)
      (le_trans (plane_coord_abs_le q i) hq)

  fin_cases i

  · change
      |(27/64 : ℝ)*(p 0)^3 -
        (27/64 : ℝ)*(q 0)^3| ≤
      (81/64 : ℝ)*R^2*|p 0-q 0|

    rw [← mul_sub, abs_mul,
      abs_of_nonneg
        (show 0 ≤ (27/64 : ℝ) by norm_num)]

    calc
      _ ≤ (27/64 : ℝ)*
          (3*R^2*|p 0-q 0|) :=
        mul_le_mul_of_nonneg_left h
          (by norm_num)
      _ = _ := by ring

  · change
      |-(27/64 : ℝ)*(p 1)^3 -
        (-(27/64 : ℝ))*(q 1)^3| ≤
      (81/64 : ℝ)*R^2*|p 1-q 1|

    rw [← mul_sub, abs_mul, abs_neg,
      abs_of_nonneg
        (show 0 ≤ (27/64 : ℝ) by norm_num)]

    calc
      _ ≤ (27/64 : ℝ)*
          (3*R^2*|p 1-q 1|) :=
        mul_le_mul_of_nonneg_left h
          (by norm_num)
      _ = _ := by ring


/-- Sharp radius-dependent Lipschitz bound
    for the explicit cubic inverse. -/
theorem cubicInverse_lipschitz
    (p q : Plane) (R : ℝ)
    (hp : ‖p‖ ≤ R)
    (hq : ‖q‖ ≤ R) :
    ‖cubicInverse p-cubicInverse q‖ ≤
      (81/64 : ℝ)*R^2*‖p-q‖ := by

  let L : ℝ := (81/64 : ℝ)*R^2

  have hL : 0 ≤ L := by
    dsimp [L]
    positivity

  have hc (i : Fin 2) :
      |(cubicInverse p-cubicInverse q) i| ≤
        L*|(p-q) i| := by

    exact cubicInverse_coord_lipschitz
      p q R hp hq i

  have hs (i : Fin 2) :
      ((cubicInverse p-cubicInverse q) i)^2 ≤
        L^2*((p-q) i)^2 := by

    have hh :=
      (sq_le_sq₀
        (abs_nonneg _)
        (mul_nonneg hL (abs_nonneg _))).mpr
        (hc i)

    simpa only [mul_pow, sq_abs] using hh

  change
    ‖cubicInverse p-cubicInverse q‖ ≤
      L*‖p-q‖

  apply (sq_le_sq₀
    (norm_nonneg _)
    (mul_nonneg hL (norm_nonneg _))).mp

  rw [plane_norm_squared
        (cubicInverse p-cubicInverse q),
      mul_pow,
      plane_norm_squared (p-q),
      mul_add]

  exact add_le_add (hs 0) (hs 1)


/-- Initial comparison between two inverse
    gradient points when the gradients differ
    by at most epsilon. -/
theorem initial_inverse_comparison
    (x p q : Plane)
    (ε : ℝ)
    (hε : 0 ≤ ε)
    (hsmall : ε ≤ 1)
    (hp : ‖p‖ ≤ 1)
    (hclose : ‖q-p‖ ≤ ε)
    (hinverse : cubicInverse q = x) :
    ‖x-cubicInverse p‖ ≤
      (81/16 : ℝ)*ε := by

  have hq : ‖q‖ ≤ 2 := by
    calc
      ‖q‖ = ‖(q-p)+p‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖q-p‖+‖p‖ :=
        norm_add_le _ _
      _ ≤ 2 := by linarith

  have hp₂ : ‖p‖ ≤ 2 := by
    linarith

  have h :=
    cubicInverse_lipschitz q p 2 hq hp₂

  rw [hinverse] at h

  calc
    ‖x-cubicInverse p‖ ≤
        (81/64 : ℝ)*2^2*‖q-p‖ := h
    _ ≤ (81/64 : ℝ)*2^2*ε :=
      mul_le_mul_of_nonneg_left
        hclose (by norm_num)
    _ = _ := by ring


#print axioms scalar_cube_lipschitz
#print axioms plane_norm_squared
#print axioms plane_coord_abs_le
#print axioms cubicInverse_coord_lipschitz
#print axioms cubicInverse_lipschitz
#print axioms initial_inverse_comparison

end PlanarC43

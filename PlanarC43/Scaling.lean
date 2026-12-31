import PlanarC43.RadialGrowth

noncomputable section
open Set Filter
open scoped Topology

namespace PlanarC43

/-- Affine spatial normalization. -/
def affinePoint
    (a : Plane) (r : ℝ) (x : Plane) : Plane :=
  a + r • x


/-- General scaling, also applicable to
    vector-valued and operator-valued functions. -/
def scaledField
    {E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (a : Plane) (r c : ℝ)
    (b : E) (f : Plane → E) : Plane → E :=
  fun x => c • f (affinePoint a r x) + b


/-- Fréchet derivative of the affine map. -/
theorem affinePoint_hasFDerivAt
    (a : Plane) (r : ℝ) (x : Plane) :
    HasFDerivAt (affinePoint a r)
      (r • ContinuousLinearMap.id ℝ Plane) x := by

  have hid :
      HasFDerivAt
        (fun y : Plane => y)
        (ContinuousLinearMap.id ℝ Plane) x :=
    hasFDerivAt_id x

  exact (hid.const_smul r).const_add a


/-- Affine maps multiply distances by r. -/
theorem affinePoint_dist
    (a x y : Plane) (r : ℝ)
    (hr : 0 < r) :
    dist (affinePoint a r x)
      (affinePoint a r y) =
        r * dist x y := by

  rw [dist_eq_norm, dist_eq_norm]

  have heq :
      affinePoint a r x -
        affinePoint a r y =
      r • (x-y) := by

    simp only [affinePoint, smul_sub]
    abel

  rw [heq, norm_smul,
    Real.norm_eq_abs, abs_of_pos hr]


/-- The inverse affine map is a left inverse. -/
theorem affinePoint_left_inverse
    (a x : Plane) (r : ℝ)
    (hr : r ≠ 0) :
    affinePoint (-(r⁻¹ • a)) r⁻¹
      (affinePoint a r x) = x := by

  unfold affinePoint

  rw [smul_add, smul_smul,
    inv_mul_cancel₀ hr, one_smul]

  abel


/-- The inverse affine map is a right inverse. -/
theorem affinePoint_right_inverse
    (a x : Plane) (r : ℝ)
    (hr : r ≠ 0) :
    affinePoint a r
      (affinePoint (-(r⁻¹ • a)) r⁻¹ x) = x := by

  simp only [affinePoint, smul_add,
    smul_neg, smul_smul,
    mul_inv_cancel₀ hr, one_smul]

  abel


/-- General chain rule for rescaled fields.

    The codomain may itself be a space of
    continuous linear maps. -/
theorem scaledField_hasFDerivAt
    {E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (a : Plane) (r c : ℝ)
    (b : E) (f : Plane → E)
    (x : Plane)
    (hf : DifferentiableAt ℝ f
      (affinePoint a r x)) :
    HasFDerivAt
      (scaledField a r c b f)
      ((c*r) • fderiv ℝ f
        (affinePoint a r x)) x := by

  have ha :=
    affinePoint_hasFDerivAt a r x

  have hcomp :=
    hf.hasFDerivAt.comp x ha

  have hscaled :=
    (hcomp.const_smul c).add_const b

  have hL :
      c •
        ((fderiv ℝ f (affinePoint a r x)).comp
          (r • ContinuousLinearMap.id ℝ Plane)) =
      (c*r) • fderiv ℝ f
        (affinePoint a r x) := by

    apply ContinuousLinearMap.ext
    intro y

    simp [smul_smul]

  rw [hL] at hscaled

  exact hscaled


/-- First derivative scaling identity. -/
theorem scaledField_fderiv
    {E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (a : Plane) (r c : ℝ)
    (b : E) (f : Plane → E)
    (x : Plane)
    (hf : DifferentiableAt ℝ f
      (affinePoint a r x)) :
    fderiv ℝ (scaledField a r c b f) x =
      (c*r) • fderiv ℝ f
        (affinePoint a r x) :=
  (scaledField_hasFDerivAt
    a r c b f x hf).fderiv


/-- Gradient scaling identity. -/
theorem scaledField_gradient
    (a : Plane) (r c b : ℝ)
    (u : ScalarField) (x : Plane)
    (hu : DifferentiableAt ℝ u
      (affinePoint a r x)) :
    grad (scaledField a r c b u) x =
      (c*r) • grad u (affinePoint a r x) := by

  have hg :=
    hu.hasGradientAt

  have hdual :=
    (hasGradientAt_iff_hasFDerivAt.mp hg).fderiv

  have hG :
      HasGradientAt
        (scaledField a r c b u)
        ((c*r) • grad u
          (affinePoint a r x)) x := by

    apply hasGradientAt_iff_hasFDerivAt.mpr

    rw [map_smul]

    change HasFDerivAt
      (scaledField a r c b u)
      ((c*r) •
        (InnerProductSpace.toDual ℝ Plane)
          (gradient u (affinePoint a r x))) x

    rw [← hdual]

    exact scaledField_hasFDerivAt
      a r c b u x hu

  exact hG.gradient


/-- Rescaling preserves C² regularity
    of smooth test functions. -/
theorem scaledField_contDiff
    (a : Plane) (r c b : ℝ)
    (φ : ScalarField)
    (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 2
      (scaledField a r c b φ) := by

  have hi :
      ContDiff ℝ 2 (fun x : Plane => x) :=
    contDiff_id

  have hr :
      ContDiff ℝ 2 (fun _ : Plane => r) :=
    contDiff_const

  have ha :
      ContDiff ℝ 2 (fun _ : Plane => a) :=
    contDiff_const

  have hA : ContDiff ℝ 2 (affinePoint a r) := by
    unfold affinePoint
    exact ha.add (hr.smul hi)

  have hcomp :
      ContDiff ℝ 2
        (fun x : Plane => φ (affinePoint a r x)) :=
    hφ.comp hA

  have hc :
      ContDiff ℝ 2 (fun _ : Plane => c) :=
    contDiff_const

  have hb :
      ContDiff ℝ 2 (fun _ : Plane => b) :=
    contDiff_const

  change ContDiff ℝ 2
    (fun x : Plane =>
      c * φ (affinePoint a r x) + b)

  exact (hc.mul hcomp).add hb


/-- Second derivative scaling identity.

    This is an operator-valued derivative,
    consistent with infinityLaplacian. -/
theorem scaledField_second_fderiv
    (a : Plane) (r c b : ℝ)
    (φ : ScalarField) (x : Plane)
    (hφ : ContDiff ℝ 2 φ) :
    fderiv ℝ
      (fderiv ℝ (scaledField a r c b φ)) x =
      (c*r*r) •
        fderiv ℝ (fderiv ℝ φ)
          (affinePoint a r x) := by

  have hd : Differentiable ℝ φ :=
    hφ.differentiable (by norm_num)

  have hfun :
      fderiv ℝ (scaledField a r c b φ) =
        scaledField a r (c*r)
          (0 : Plane →L[ℝ] ℝ)
          (fderiv ℝ φ) := by

    funext y

    simpa only [scaledField, add_zero] using
      scaledField_fderiv
        a r c b φ y
        (hd (affinePoint a r y))

  have h₁ : ContDiff ℝ 1 (fderiv ℝ φ) :=
    hφ.fderiv_right (by norm_num)

  have hdiff :
      Differentiable ℝ (fderiv ℝ φ) :=
    h₁.differentiable (by norm_num)

  rw [hfun]

  exact scaledField_fderiv
    a r (c*r)
    (0 : Plane →L[ℝ] ℝ)
    (fderiv ℝ φ) x
    (hdiff (affinePoint a r x))


/-- Exact scaling of the unnormalized
    infinity Laplacian on smooth tests. -/
theorem infinityLaplacian_scaling
    (a : Plane) (r c b : ℝ)
    (φ : ScalarField) (x : Plane)
    (hφ : ContDiff ℝ 2 φ) :
    infinityLaplacian
      (scaledField a r c b φ) x =
      c^3*r^4 *
        infinityLaplacian φ
          (affinePoint a r x) := by

  have hd : Differentiable ℝ φ :=
    hφ.differentiable (by norm_num)

  unfold infinityLaplacian

  rw [scaledField_second_fderiv
        a r c b φ x hφ,
      scaledField_gradient a r c b φ x
        (hd (affinePoint a r x))]

  simp only [ContinuousLinearMap.smul_apply,
    map_smul, smul_eq_mul]

  ring


/-- Positive-radius balls are transported
    exactly by the affine normalization. -/
theorem affinePoint_preimage_ball
    (a : Plane) (r : ℝ)
    (hr : 0 < r) :
    (affinePoint a r) ⁻¹' Metric.ball a r =
      B 1 := by

  ext x

  change
    dist (affinePoint a r x) a < r ↔
      dist x 0 < 1

  have hd :
      dist (affinePoint a r x) a =
        r * dist x 0 := by

    simpa [affinePoint] using
      affinePoint_dist a x (0 : Plane) r hr

  rw [hd]

  constructor

  · intro h
    exact (mul_lt_mul_left hr).mp
      (by simpa only [mul_one] using h)

  · intro h
    simpa only [mul_one] using
      (mul_lt_mul_left hr).mpr h


#print axioms affinePoint_hasFDerivAt
#print axioms affinePoint_dist
#print axioms affinePoint_left_inverse
#print axioms affinePoint_right_inverse
#print axioms scaledField_hasFDerivAt
#print axioms scaledField_fderiv
#print axioms scaledField_gradient
#print axioms scaledField_contDiff
#print axioms scaledField_second_fderiv
#print axioms infinityLaplacian_scaling
#print axioms affinePoint_preimage_ball

end PlanarC43

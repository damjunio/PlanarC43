import PlanarC43.FourierEvolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
open MeasureTheory
open scoped Interval

namespace PlanarC43

/-- The derivative of a differentiable periodic
    function agrees at the endpoints of a period. -/
theorem periodic_derivative_endpoint
    (f f₁ : ℝ → ℝ) (L : ℝ)
    (hf : ∀ x : ℝ, HasDerivAt f (f₁ x) x)
    (hp : ∀ x : ℝ, f (x + L) = f x) :
    f₁ L = f₁ 0 := by
  have heq : (fun x : ℝ => f (x + L)) = f :=
    funext hp

  have hshift :
      HasDerivAt
        (fun x : ℝ => f (x + L))
        (f₁ L) 0 := by
    simpa only [Function.comp_def, zero_add, mul_one]
      using (hf (0 + L)).comp 0
        ((hasDerivAt_id' (0 : ℝ)).add_const L)

  rw [heq] at hshift
  exact hshift.unique (hf 0)


/-- Twice integrating by parts against a periodic
    eigenfunction of the second derivative. -/
theorem periodic_eigenfunction_ibp
    (f f₁ f₂ w w₁ : ℝ → ℝ) (L lam : ℝ)
    (hf : ∀ x : ℝ, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x : ℝ, HasDerivAt f₁ (f₂ x) x)
    (hf₂ : Continuous f₂)
    (hw : ∀ x : ℝ, HasDerivAt w (w₁ x) x)
    (hw₁ : ∀ x : ℝ,
      HasDerivAt w₁ (lam * w x) x)
    (hfp : ∀ x : ℝ, f (x + L) = f x)
    (hwp : ∀ x : ℝ, w (x + L) = w x) :
    (∫ x in 0..L, w x * f₂ x) =
      lam * (∫ x in 0..L, w x * f x) := by

  have hf₁c : Continuous f₁ :=
    continuous_iff_continuousAt.mpr
      (fun x => (hf₁ x).continuousAt)

  have hwc : Continuous w :=
    continuous_iff_continuousAt.mpr
      (fun x => (hw x).continuousAt)

  have hw₁c : Continuous w₁ :=
    continuous_iff_continuousAt.mpr
      (fun x => (hw₁ x).continuousAt)

  have hlamw : Continuous (fun x => lam * w x) :=
    continuous_const.mul hwc

  have hfEnd : f L = f 0 := by
    simpa only [zero_add] using hfp 0

  have hwEnd : w L = w 0 := by
    simpa only [zero_add] using hwp 0

  have hf₁End : f₁ L = f₁ 0 :=
    periodic_derivative_endpoint f f₁ L hf hfp

  have hw₁End : w₁ L = w₁ 0 :=
    periodic_derivative_endpoint w w₁ L hw hwp

  have hfirst :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := 0) (b := L)
      (fun x _ => hw x)
      (fun x _ => hf₁ x)
      (hw₁c.intervalIntegrable 0 L)
      (hf₂.intervalIntegrable 0 L)

  have hsecond :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := 0) (b := L)
      (fun x _ => hw₁ x)
      (fun x _ => hf x)
      (hlamw.intervalIntegrable 0 L)
      (hf₁c.intervalIntegrable 0 L)

  rw [hf₁End, hwEnd, sub_self, zero_sub] at hfirst
  rw [hfEnd, hw₁End, sub_self, zero_sub] at hsecond

  simp_rw [mul_assoc] at hsecond
  rw [intervalIntegral.integral_const_mul] at hsecond

  linarith only [hfirst, hsecond]


/-- Integration by parts against an arbitrary
    phase-shifted Fourier harmonic. -/
theorem fourier_harmonic_ibp
    (f f₁ f₂ : ℝ → ℝ) (n : ℕ) (φ : ℝ)
    (hf : ∀ x : ℝ, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x : ℝ, HasDerivAt f₁ (f₂ x) x)
    (hf₂ : Continuous f₂)
    (hp : ∀ x : ℝ,
      f (x + 2 * Real.pi) = f x) :
    (∫ x in 0..(2 * Real.pi),
      Real.cos ((n : ℝ)*x + φ) * f₂ x) =
    -(n : ℝ)^2 *
      (∫ x in 0..(2 * Real.pi),
        Real.cos ((n : ℝ)*x + φ) * f x) := by

  have hlin (x : ℝ) :
      HasDerivAt
        (fun y : ℝ => (n : ℝ)*y + φ)
        (n : ℝ) x := by
    simpa only [mul_one] using
      ((hasDerivAt_id' x).const_mul
        (n : ℝ)).add_const φ

  have hw (x : ℝ) :
      HasDerivAt
        (fun y : ℝ => Real.cos ((n : ℝ)*y + φ))
        (-(n : ℝ)*Real.sin ((n : ℝ)*x + φ))
        x := by
    convert
      (Real.hasDerivAt_cos ((n : ℝ)*x + φ)).comp
        x (hlin x) using 1 <;> ring

  have hw₁ (x : ℝ) :
      HasDerivAt
        (fun y : ℝ =>
          -(n : ℝ)*Real.sin ((n : ℝ)*y + φ))
        (-(n : ℝ)^2 *
          Real.cos ((n : ℝ)*x + φ)) x := by
    convert
      ((Real.hasDerivAt_sin ((n : ℝ)*x + φ)).comp
        x (hlin x)).const_mul (-(n : ℝ))
      using 1 <;> ring

  have hwp (x : ℝ) :
      Real.cos ((n : ℝ)*(x + 2*Real.pi) + φ) =
        Real.cos ((n : ℝ)*x + φ) := by
    rw [show (n : ℝ)*(x + 2*Real.pi) + φ =
      ((n : ℝ)*x + φ) + (n : ℝ)*(2*Real.pi)
      by ring]
    exact Real.cos_add_nat_mul_two_pi _ n

  exact periodic_eigenfunction_ibp
    f f₁ f₂
    (fun x => Real.cos ((n : ℝ)*x + φ))
    (fun x => -(n : ℝ)*Real.sin ((n : ℝ)*x + φ))
    (2*Real.pi) (-(n : ℝ)^2)
    hf hf₁ hf₂ hw hw₁ hp hwp

#print axioms periodic_derivative_endpoint
#print axioms periodic_eigenfunction_ibp
#print axioms fourier_harmonic_ibp

end PlanarC43

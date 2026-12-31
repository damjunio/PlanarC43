import PlanarC43.FourierBounds
import Mathlib.Analysis.Fourier.AddCircle

noncomputable section
open MeasureTheory Set AddCircle ContinuousMap
open scoped Interval

namespace PlanarC43

/-- Fourier coefficients of a periodic derivative,
    using an arbitrary phase shift. -/
theorem derivative_fourier_coeff
    (f f₁ : ℝ → ℝ) (n : ℕ) (φ : ℝ)
    (hf : ∀ x : ℝ, HasDerivAt f (f₁ x) x)
    (hf₁ : Continuous f₁)
    (hp : ∀ x : ℝ,
      f (x + 2*Real.pi) = f x) :
    (∫ x in 0..(2*Real.pi),
      Real.cos ((n : ℝ)*x + φ) * f₁ x) =
    (n : ℝ) *
      (∫ x in 0..(2*Real.pi),
        Real.cos ((n : ℝ)*x +
          (φ - Real.pi/2)) * f x) := by

  let L : ℝ := 2*Real.pi

  have hlin (x : ℝ) :
      HasDerivAt
        (fun y : ℝ => (n : ℝ)*y + φ)
        (n : ℝ) x := by
    simpa only [mul_one] using
      ((hasDerivAt_id' x).const_mul
        (n : ℝ)).add_const φ

  have hw (x : ℝ) :
      HasDerivAt
        (fun y : ℝ =>
          Real.cos ((n : ℝ)*y + φ))
        (-(n : ℝ)*Real.sin
          ((n : ℝ)*x + φ)) x := by
    convert
      (Real.hasDerivAt_cos
        ((n : ℝ)*x + φ)).comp
          x (hlin x) using 1 <;> ring

  have hw₁c :
      Continuous
        (fun x : ℝ =>
          -(n : ℝ)*Real.sin
            ((n : ℝ)*x + φ)) := by
    fun_prop

  have hfEnd : f L = f 0 := by
    simpa [L] using hp 0

  have hwp (x : ℝ) :
      Real.cos ((n : ℝ)*(x + L) + φ) =
        Real.cos ((n : ℝ)*x + φ) := by
    dsimp [L]
    rw [show (n : ℝ)*(x + 2*Real.pi) + φ =
      ((n : ℝ)*x + φ) +
        (n : ℝ)*(2*Real.pi) by ring]
    exact Real.cos_add_nat_mul_two_pi _ n

  have hwEnd :
      Real.cos ((n : ℝ)*L + φ) =
        Real.cos ((n : ℝ)*0 + φ) := by
    simpa only [zero_add] using hwp 0

  have hibp :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := 0) (b := L)
      (fun x _ => hw x)
      (fun x _ => hf x)
      (hw₁c.intervalIntegrable 0 L)
      (hf₁.intervalIntegrable 0 L)

  rw [hfEnd, hwEnd, sub_self, zero_sub] at hibp

  have hshift (x : ℝ) :
      Real.cos ((n : ℝ)*x +
        (φ - Real.pi/2)) =
      Real.sin ((n : ℝ)*x + φ) := by
    rw [show (n : ℝ)*x + (φ - Real.pi/2) =
      ((n : ℝ)*x + φ) - Real.pi/2 by ring,
      Real.cos_sub, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    ring

  have hprod (x : ℝ) :
      (-(n : ℝ)*Real.sin
        ((n : ℝ)*x + φ))*f x =
      -(n : ℝ) *
        (Real.cos ((n : ℝ)*x +
          (φ - Real.pi/2))*f x) := by
    rw [hshift]
    ring

  simp_rw [hprod] at hibp
  rw [intervalIntegral.integral_const_mul] at hibp

  change
    (∫ x in 0..L,
      Real.cos ((n : ℝ)*x + φ)*f₁ x) =
    (n : ℝ) *
      (∫ x in 0..L,
        Real.cos ((n : ℝ)*x +
          (φ - Real.pi/2))*f x)

  linarith only [hibp]


/-- The angular derivative of a periodic
    function has zero mean. -/
theorem derivative_mean_zero
    (f f₁ : ℝ → ℝ)
    (hf : ∀ x : ℝ, HasDerivAt f (f₁ x) x)
    (hf₁ : Continuous f₁)
    (hp : ∀ x : ℝ,
      f (x + 2*Real.pi) = f x) :
    (∫ x in 0..(2*Real.pi), f₁ x) = 0 := by
  simpa using
    derivative_fourier_coeff f f₁ 0 0 hf hf₁ hp


/-- Absolute Fourier coefficient bounds imply
    pointwise bounds for continuous functions
    on the circle. -/
theorem circle_pointwise_bound
    {T : ℝ} [Fact (0 < T)]
    (f : C(AddCircle T, ℂ))
    (g : ℤ → ℝ) (A : ℝ)
    (hg : HasSum g A)
    (hcoeff : ∀ n : ℤ,
      ‖fourierCoeff f n‖ ≤ g n)
    (x : AddCircle T) :
    ‖f x‖ ≤ A := by

  have hnorm :
      Summable
        (fun n : ℤ => ‖fourierCoeff f n‖) :=
    Summable.of_nonneg_of_le
      (fun n => norm_nonneg _)
      hcoeff hg.summable

  have hsum : Summable (fourierCoeff f) :=
    hnorm.of_norm

  have hrec :=
    has_pointwise_sum_fourier_series_of_summable
      hsum x

  rw [← hrec.tsum_eq]

  apply tsum_of_norm_bounded hg

  intro n

  have hn : ‖fourier n x‖ = 1 :=
    Circle.norm_coe _

  rw [norm_smul, hn, mul_one]
  exact hcoeff n


#print axioms derivative_fourier_coeff
#print axioms derivative_mean_zero
#print axioms circle_pointwise_bound

end PlanarC43

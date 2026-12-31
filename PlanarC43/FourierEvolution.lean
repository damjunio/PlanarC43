import PlanarC43.FourierSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace PlanarC43

/-- Exact evolution of a scalar solution of
    c' = a*c on the positive time axis. -/
theorem linear_mode_evolution
    (c : ℝ → ℝ) (a : ℝ)
    (hc : ∀ t : ℝ, 0 < t →
      HasDerivAt c (a * c t) t)
    (t : ℝ) (ht : 0 < t) :
    c t = c 1 * Real.exp (a * (t - 1)) := by
  let g : ℝ → ℝ :=
    fun x => Real.exp (-a * (x - 1)) * c x

  have hg : ∀ x : ℝ, 0 < x →
      HasDerivAt g 0 x := by
    intro x hx
    have hlin :
        HasDerivAt
          (fun u : ℝ => -a * (u - 1))
          (-a) x := by
      simpa only [mul_one] using
        ((hasDerivAt_id' x).sub_const 1).const_mul (-a)

    have hp := hlin.exp.mul (hc x hx)

    change HasDerivAt
      (fun u : ℝ =>
        Real.exp (-a * (u - 1)) * c u) 0 x

    convert hp using 1 <;> ring

  have hd :
      DifferentiableOn ℝ g (Set.Ioi 0) := by
    intro x hx
    exact (hg x hx).differentiableAt.differentiableWithinAt

  have hz :
      Set.EqOn (deriv g) (0 : ℝ → ℝ)
        (Set.Ioi 0) := by
    intro x hx
    change deriv g x = 0
    exact (hg x hx).deriv

  have hconst : g t = g 1 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero
      (convex_Ioi (0 : ℝ)).isPreconnected
      hd hz ht (by norm_num)

  change
    Real.exp (-a * (t - 1)) * c t =
      Real.exp (-a * (1 - 1)) * c 1 at hconst

  simp only [sub_self, mul_zero,
    Real.exp_zero, one_mul] at hconst

  calc
    c t = Real.exp (a * (t - 1)) *
        (Real.exp (-a * (t - 1)) * c t) := by
      rw [← mul_assoc, ← Real.exp_add,
        show a * (t - 1) + -a * (t - 1) = 0 by ring,
        Real.exp_zero, one_mul]
    _ = c 1 * Real.exp (a * (t - 1)) := by
      rw [hconst, mul_comm]


/-- Evolution of all real Fourier modes. -/
theorem fourier_mode_evolution
    (c : ℕ → ℝ → ℝ)
    (hc : ∀ (n : ℕ) (t : ℝ), 0 < t →
      HasDerivAt (c n)
        ((1 - (n : ℝ)^2) * c n t) t)
    (n : ℕ) (t : ℝ) (ht : 0 < t) :
    c n t = c n 1 *
      Real.exp ((1 - (n : ℝ)^2) * (t - 1)) := by
  exact linear_mode_evolution
    (c n) (1 - (n : ℝ)^2) (hc n) t ht


/-- Every bounded solution of the zeroth
    mode equation vanishes identically. -/
theorem bounded_mean_mode
    (c : ℝ → ℝ) (M : ℝ)
    (hc : ∀ t : ℝ, 0 < t →
      HasDerivAt c (c t) t)
    (hb : ∀ t : ℝ, 1 ≤ t → |c t| ≤ M) :
    ∀ t : ℝ, 0 < t → c t = 0 := by
  have hode : ∀ t : ℝ, 0 < t →
      HasDerivAt c (1 * c t) t := by
    intro t ht
    simpa only [one_mul] using hc t ht

  have hform : ∀ t : ℝ, 0 < t →
      c t = c 1 * Real.exp (t - 1) := by
    intro t ht
    simpa only [one_mul] using
      linear_mode_evolution c 1 hode t ht

  have hzero : c 1 = 0 :=
    mean_mode_zero (c 1) M (by
      intro t ht
      rw [← hform t (by linarith)]
      exact hb t ht)

  intro t ht
  rw [hform t ht, hzero, zero_mul]

#print axioms linear_mode_evolution
#print axioms fourier_mode_evolution
#print axioms bounded_mean_mode

end PlanarC43

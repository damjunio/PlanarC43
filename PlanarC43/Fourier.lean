import PlanarC43.Inputs

noncomputable section
namespace PlanarC43

/-- Boundedness eliminates the growing
    zeroth Fourier mode. -/
theorem mean_mode_zero
    (c M : ℝ)
    (hb : ∀ t : ℝ, 1 ≤ t →
      |c * Real.exp (t - 1)| ≤ M) :
    c = 0 := by
  by_contra hc
  have hp : 0 < |c| := abs_pos.mpr hc
  let s : ℝ := (|M| + 1) / |c|
  have hs : 0 ≤ s := by
    dsimp [s]
    positivity
  have ht : 1 ≤ 1 + s := by linarith
  have hB := hb (1 + s) ht
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hB
  have he : s ≤ Real.exp ((1 + s) - 1) := by
    rw [show (1 + s) - 1 = s by ring]
    linarith [Real.add_one_le_exp s]
  have hm := mul_le_mul_of_nonneg_left he (abs_nonneg c)
  have hprod : |c| * s = |M| + 1 := by
    dsimp [s]
    field_simp [ne_of_gt hp] <;> ring
  rw [hprod] at hm
  linarith [le_abs_self M]

/-- The stationary first Fourier mode. -/
theorem first_mode_stationary (t : ℝ) :
    Real.exp ((1 - (1 : ℝ)^2) * (t - 1)) = 1 := by
  simp

/-- Spectral separation above the second mode. -/
theorem higher_mode_gap (n : ℝ) (hn : 2 ≤ n) :
    n^2 - 4 ≥ 2 * (n - 2) := by
  nlinarith [sq_nonneg (n - 2)]

#print axioms mean_mode_zero
#print axioms first_mode_stationary
#print axioms higher_mode_gap

end PlanarC43

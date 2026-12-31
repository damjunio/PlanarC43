import PlanarC43.Definitions

namespace PlanarC43

/-- A polynomial form of (a+b)^3 ≤ 4(a^3+b^3). -/
theorem cube_sum (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)^3 ≤ 4*(a^3+b^3) := by
  have h : 0 ≤ 3*(a+b)*(a-b)^2 := by positivity
  nlinarith only [h]

/-- Far-pair estimate in Proposition 4.1. The radial estimates are
    cubed to avoid real-power identities; the result is equivalent to
    a 1/3-Hölder estimate with the cube root of the displayed constant. -/
theorem radial_far_pair (g : VectorField) (x y z : Plane) (A K : ℝ)
    (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hx : ‖g x‖^3 ≤ A * dist x z)
    (hy : ‖g y‖^3 ≤ A * dist y z)
    (hfar : dist x z ≤ K * dist x y) :
    dist (g x) (g y)^3 ≤ 4*A*(2*K+1)*dist x y := by
  have htri : dist y z ≤ dist x y + dist x z := by
    simpa only [dist_comm y x] using dist_triangle y x z
  have hdist : dist x z + dist y z ≤ (2*K+1)*dist x y := by
    nlinarith only [htri, hfar]
  have hmul := mul_le_mul_of_nonneg_left hdist hA
  have hsum : ‖g x‖^3 + ‖g y‖^3 ≤ A*((2*K+1)*dist x y) := by
    nlinarith only [hx, hy, hmul]
  have hnorm : dist (g x) (g y) ≤ ‖g x‖ + ‖g y‖ := by
    rw [dist_eq_norm]
    exact norm_sub_le _ _
  have hcube : dist (g x) (g y)^3 ≤ (‖g x‖+‖g y‖)^3 := by gcongr
  calc
    dist (g x) (g y)^3 ≤ (‖g x‖+‖g y‖)^3 := hcube
    _ ≤ 4*(‖g x‖^3+‖g y‖^3) := cube_sum _ _ (norm_nonneg _) (norm_nonneg _)
    _ ≤ 4*(A*((2*K+1)*dist x y)) := by linarith only [hsum]
    _ = 4*A*(2*K+1)*dist x y := by ring

end PlanarC43

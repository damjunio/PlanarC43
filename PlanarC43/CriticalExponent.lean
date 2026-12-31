import PlanarC43.NonzeroSlope

noncomputable section

namespace PlanarC43

/-- Homogeneity of the quasiradial
    infinity-harmonic profile of degree d. -/
def criticalExponent (d : ℕ) : ℝ :=
  (d : ℝ)^2 / (2*(d : ℝ)-1)


theorem criticalExponent_two :
    criticalExponent 2 = fourThirds := by

  norm_num [criticalExponent, fourThirds]


/-- Every degree above two has a
    strictly larger homogeneity. -/
theorem criticalExponent_ge_nineFifths
    (d : ℕ)
    (hd : 3 ≤ d) :
    (9/5 : ℝ) ≤ criticalExponent d := by

  have hd' : (3 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast hd

  have hden :
      0 < 2*(d : ℝ)-1 := by
    linarith

  unfold criticalExponent

  apply (le_div_iff₀ hden).mpr

  have hprod :
      0 ≤ ((d : ℝ)-3) *
        ((d : ℝ)-3/5) :=
    mul_nonneg
      (by linarith)
      (by linarith)

  nlinarith only [hprod]


theorem criticalExponent_gt_fourThirds
    (d : ℕ)
    (hd : 3 ≤ d) :
    fourThirds < criticalExponent d := by

  have hh :=
    criticalExponent_ge_nineFifths d hd

  unfold fourThirds

  linarith only [hh]


/-- A function cannot simultaneously
    have lower growth of order a and
    upper growth of strictly higher order b
    at every sufficiently small radius. -/
theorem incompatible_growth_exponents
    (F : ℝ → ℝ)
    (a b C r₀ : ℝ)
    (hab : a < b)
    (hC : 0 < C)
    (hr₀ : 0 < r₀)
    (hlower :
      ∀ t : ℝ, 0 < t → t < 1 →
        t^a ≤ F t)
    (hupper :
      ∀ t : ℝ, 0 < t →
        t < r₀ → t < 1 →
        F t ≤ C*t^b) :
    False := by

  let gap : ℝ := b-a

  have hgap : 0 < gap := by
    dsimp [gap]
    linarith

  -- Choose an explicit sufficiently
  -- small radius.

  let s : ℝ :=
    (1/(2*C))^gap⁻¹

  have hs : 0 < s := by

    dsimp [s]

    apply Real.rpow_pos_of_pos

    positivity

  have hsPow :
      s^gap = 1/(2*C) := by

    dsimp [s]

    exact Real.rpow_inv_rpow
      (by positivity)
      (ne_of_gt hgap)

  let t : ℝ :=
    min (r₀/2) (min (1/2) s)

  have ht : 0 < t := by

    dsimp [t]

    exact lt_min
      (by positivity)
      (lt_min (by norm_num) hs)

  have htr₀ :
      t < r₀ := by

    have hh : t ≤ r₀/2 :=
      min_le_left _ _

    linarith

  have htHalf :
      t ≤ 1/2 :=
    (min_le_right
      (r₀/2) (min (1/2) s)).trans
        (min_le_left _ _)

  have htOne : t < 1 := by
    linarith only [htHalf]

  have hts : t ≤ s :=
    (min_le_right
      (r₀/2) (min (1/2) s)).trans
        (min_le_right _ _)

  -- At this radius C*t^gap is at most 1/2.

  have hsmall :
      C*t^gap ≤ 1/2 := by

    calc
      C*t^gap ≤ C*s^gap :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow
            ht.le hts hgap.le)
          hC.le

      _ = C*(1/(2*C)) := by
        rw [hsPow]

      _ = 1/2 := by
        field_simp [ne_of_gt hC] <;> ring

  have hboth :
      t^a ≤ C*t^b :=
    (hlower t ht htOne).trans
      (hupper t ht htr₀ htOne)

  have hb :
      b = a+gap := by

    dsimp [gap]

    ring

  have hfactor :
      t^b = t^a*t^gap := by

    rw [hb, Real.rpow_add ht]

  have hta : 0 < t^a :=
    Real.rpow_pos_of_pos ht _

  have hineq :
      t^a*1 ≤ t^a*(C*t^gap) := by

    rw [mul_one]

    calc
      t^a ≤ C*t^b := hboth

      _ = t^a*(C*t^gap) := by
        rw [hfactor]
        ring

  have hone :
      1 ≤ C*t^gap :=
    (mul_le_mul_left hta).mp hineq

  linarith only [hone, hsmall]


/-- The lower growth condition produced
    by first-crossing compactness excludes
    all critical profiles of degree >= 3. -/
theorem higher_critical_degree_impossible
    (v : ScalarField)
    (d : ℕ)
    (hd : 3 ≤ d)
    (hlower : LowerGrowth v)
    (hupper : CriticalGrowth v d) :
    False := by

  obtain ⟨C, r₀, hC, hr₀, hbound⟩ :=
    hupper

  apply incompatible_growth_exponents
    (fun t : ℝ =>
      sSup ((fun x => |v x|) '' B t))
    fourThirds
    (criticalExponent d)
    C r₀
    (criticalExponent_gt_fourThirds d hd)
    hC hr₀

  · exact hlower

  · intro t ht htr₀ htOne

    exact hbound t ht htr₀ htOne


/-- Rigidity of the critical degree
    at the endpoint growth rate. -/
theorem critical_degree_eq_two
    (v : ScalarField)
    (d : ℕ)
    (hd : 2 ≤ d)
    (hlower : LowerGrowth v)
    (hupper : CriticalGrowth v d) :
    d = 2 := by

  by_contra hne

  have hd₃ : 3 ≤ d := by
    omega

  exact higher_critical_degree_impossible
    v d hd₃ hlower hupper


#print axioms criticalExponent_two
#print axioms criticalExponent_ge_nineFifths
#print axioms criticalExponent_gt_fourThirds
#print axioms incompatible_growth_exponents
#print axioms higher_critical_degree_impossible
#print axioms critical_degree_eq_two

end PlanarC43

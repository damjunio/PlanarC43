import PlanarC43.ViscosityStability

noncomputable section

open Set

namespace PlanarC43

private theorem fc_abs_le_add_error
    (a b ε : ℝ)
    (h : |a - b| ≤ ε) :
    |a| ≤ |b| + ε := by
  calc
    |a| = |(a - b) + b| := by
      rw [sub_add_cancel]
    _ ≤ |a - b| + |b| := abs_add_le _ _
    _ ≤ |b| + ε := by linarith

/-- Lower growth survives locally uniform convergence,
    provided the approximating functions are uniformly
    bounded and satisfy the growth estimate eventually
    at every fixed positive radius. -/
theorem first_crossing_lower_growth_limit
    (v : ℕ → ScalarField)
    (w : ScalarField)
    (habs : ∀ j : ℕ, ∀ x ∈ B 1, |v j x| ≤ 1)
    (hconv :
      ∀ r ε : ℝ, 0 < r → r < 1 → 0 < ε →
        ∃ N : ℕ, ∀ j ≥ N, ∀ x ∈ B r,
          |v j x - w x| ≤ ε ∧
          ‖grad (v j) x - grad w x‖ ≤ ε)
    (hgrowth :
      ∀ t : ℝ, 0 < t → t < 1 →
        ∃ N : ℕ, ∀ j ≥ N,
          t ^ fourThirds ≤
            sSup ((fun x => |v j x|) '' B t)) :
    LowerGrowth w := by

  intro t ht ht1

  have h0 : (0 : Plane) ∈ B t := by
    simpa [B, Metric.mem_ball] using ht

  obtain ⟨N₀, hN₀⟩ :=
    hconv t 1 ht ht1 (by norm_num)

  have hbdd :
      BddAbove ((fun x => |w x|) '' B t) := by
    refine ⟨2, ?_⟩
    rintro y ⟨x, hx, rfl⟩

    have hxd : dist x (0 : Plane) < t := by
      simpa [B, Metric.mem_ball, dist_zero_right]
        using hx

    have hx1 : x ∈ B 1 := by
      simpa [B, Metric.mem_ball, dist_zero_right]
        using hxd.trans ht1

    have hc := (hN₀ N₀ le_rfl x hx).1

    have hc' : |w x - v N₀ x| ≤ 1 := by
      rw [abs_sub_comm]
      exact hc

    have he :=
      fc_abs_le_add_error (w x) (v N₀ x) 1 hc'

    have ha := habs N₀ x hx1

    linarith

  by_contra! hlt

  let ε : ℝ :=
    (t ^ fourThirds -
      sSup ((fun x => |w x|) '' B t)) / 2

  have hε : 0 < ε := by
    dsimp [ε]
    linarith

  obtain ⟨N₁, hN₁⟩ :=
    hconv t ε ht ht1 hε

  obtain ⟨N₂, hN₂⟩ :=
    hgrowth t ht ht1

  let j : ℕ := max N₁ N₂

  have hj₁ : N₁ ≤ j := le_max_left _ _

  have hj₂ : N₂ ≤ j := le_max_right _ _

  have hs :
      sSup ((fun x => |v j x|) '' B t) ≤
        sSup ((fun x => |w x|) '' B t) + ε := by

    apply csSup_le

    · exact ⟨|v j 0|, ⟨0, h0, rfl⟩⟩

    · rintro y ⟨x, hx, rfl⟩

      have hc := (hN₁ j hj₁ x hx).1

      have hm :
          |w x| ∈ ((fun x => |w x|) '' B t) :=
        ⟨x, hx, rfl⟩

      have hwle := le_csSup hbdd hm

      have he :=
        fc_abs_le_add_error (v j x) (w x) ε hc

      exact he.trans (add_le_add_right hwle ε)

  have hg := hN₂ j hj₂

  dsimp [ε] at hs

  linarith


/-- The first-crossing compactness input follows
    from the Evans-Savin estimate and the verified
    normalization and viscosity compactness results. -/
theorem first_crossing_compactness_verified
    (es : EvansSavin) :
    FirstCrossingCompactness := by

  classical

  intro hfail

  have hchoices :
      ∀ j : ℕ,
        ∃ (v : ScalarField) (q : Plane),
          InfinityHarmonic (B 1) v ∧
          v 0 = 0 ∧
          (∀ x ∈ B 1, |v x| ≤ 1) ∧
          OscLE v (B 1) 2 ∧
          q ≠ 0 ∧
          q ∈ B (1 / ((j : ℝ) + 1)) ∧
          ((j : ℝ) + 1) * dist q 0 ^ third <
            dist (grad v q) (grad v 0) ∧
          ∀ t : ℝ, 0 < t → t ≤ 1 →
            2 * dist q 0 ≤ t →
              t ^ fourThirds ≤
                sSup ((fun x => |v x|) '' B t) := by

    intro j

    exact exists_small_normalized_crossing
      es hfail
      ((j : ℝ) + 1)
      (1 / ((j : ℝ) + 1))
      (by positivity)
      (by positivity)

  choose v q hdata using hchoices

  have hv :
      ∀ j : ℕ, InfinityHarmonic (B 1) (v j) :=
    fun j => (hdata j).1

  have hz :
      ∀ j : ℕ, v j 0 = 0 :=
    fun j => (hdata j).2.1

  have habs :
      ∀ j : ℕ, ∀ x ∈ B 1, |v j x| ≤ 1 :=
    fun j => (hdata j).2.2.1

  have hosc :
      ∀ j : ℕ, OscLE (v j) (B 1) 2 :=
    fun j => (hdata j).2.2.2.1

  have hq :
      ∀ j : ℕ, q j ≠ 0 :=
    fun j => (hdata j).2.2.2.2.1

  have hsmall :
      ∀ j : ℕ, q j ∈ B (1 / ((j : ℝ) + 1)) :=
    fun j => (hdata j).2.2.2.2.2.1

  have hbad :
      ∀ j : ℕ, ((j : ℝ) + 1) * dist (q j) 0 ^ third <
        dist (grad (v j) (q j)) (grad (v j) 0) :=
    fun j => (hdata j).2.2.2.2.2.2.1

  have hgrowth :
      ∀ j : ℕ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        2 * dist (q j) 0 ≤ t →
          t ^ fourThirds ≤
            sSup ((fun x => |v j x|) '' B t) :=
    fun j => (hdata j).2.2.2.2.2.2.2

  -- Extract a locally C¹-convergent subsequence.

  obtain ⟨w, φ, hφ, hw, _hdiff, hlim⟩ :=
    infinityHarmonic_C1_subsequence es v hv habs

  let V : ℕ → ScalarField :=
    fun j => v (φ j)

  let Q' : ℕ → Plane :=
    fun j => q (φ j)

  have hconv :=
    local_C1_convergence_quantified V w hlim

  -- A strictly increasing subsequence has φ(j) ≥ j.

  have hφge : ∀ j : ℕ, j ≤ φ j := by
    intro j
    induction j with
    | zero =>
      exact Nat.zero_le _
    | succ j ih =>
      exact Nat.succ_le_of_lt
        (lt_of_le_of_lt ih (hφ (Nat.lt_succ_self j)))

  -- The limiting value at the origin is zero.

  have hwzero : w 0 = 0 := by

    by_contra hne

    have hp : 0 < |w 0| := abs_pos.mpr hne

    obtain ⟨N, hN⟩ :=
      hconv (1 / 2) (|w 0| / 2)
        (by norm_num)
        (by norm_num)
        (by positivity)

    have h0 : (0 : Plane) ∈ B (1 / 2) := by
      norm_num [B, Metric.mem_ball]

    have hc := (hN N le_rfl 0 h0).1

    change |v (φ N) 0 - w 0| ≤ |w 0| / 2 at hc

    rw [hz (φ N), zero_sub, abs_neg] at hc

    linarith

  -- The bad points converge to zero.

  have hqSmall :
      ∀ r : ℝ, 0 < r →
        ∃ N : ℕ, ∀ j ≥ N, Q' j ∈ B r := by

    intro r hr

    obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)

    refine ⟨N, ?_⟩

    intro j hj

    have hcast : (N : ℝ) ≤ (φ j : ℝ) := by
      exact_mod_cast (hj.trans (hφge j))

    have hp : 0 < (φ j : ℝ) + 1 := by
      positivity

    have hm : 1 < (N : ℝ) * r :=
      (div_lt_iff₀ hr).mp hN

    have hrad :
        1 / ((φ j : ℝ) + 1) < r := by

      apply (div_lt_iff₀ hp).2

      calc
        1 < (N : ℝ) * r := hm
        _ ≤ ((φ j : ℝ) + 1) * r :=
          mul_le_mul_of_nonneg_right
            (by linarith) hr.le
        _ = r * ((φ j : ℝ) + 1) := by ring

    have hd :
        dist (q (φ j)) 0 <
          1 / ((φ j : ℝ) + 1) := by
      simpa [B, Metric.mem_ball, dist_zero_right]
        using hsmall (φ j)

    change q (φ j) ∈ B r

    simpa [B, Metric.mem_ball, dist_zero_right]
      using hd.trans hrad

  -- The normalized gradient ratios remain divergent.

  have hdivergent :
      ∀ C : ℝ, 0 < C →
        ∃ N : ℕ, ∀ j ≥ N,
          C * dist (Q' j) 0 ^ third <
            dist (grad (V j) (Q' j))
              (grad (V j) 0) := by

    intro C _hC

    obtain ⟨N, hN⟩ := exists_nat_gt C

    refine ⟨N, ?_⟩

    intro j hj

    have hcast : (N : ℝ) ≤ (φ j : ℝ) := by
      exact_mod_cast (hj.trans (hφge j))

    have hCj : C ≤ (φ j : ℝ) + 1 := by
      linarith

    have hp :
        0 ≤ dist (q (φ j)) 0 ^ third :=
      Real.rpow_nonneg dist_nonneg _

    change
      C * dist (q (φ j)) 0 ^ third <
        dist (grad (v (φ j)) (q (φ j)))
          (grad (v (φ j)) 0)

    exact
      (mul_le_mul_of_nonneg_right hCj hp).trans_lt
        (hbad (φ j))

  -- At every fixed radius, sufficiently late
  -- members of the subsequence retain lower growth.

  have heventualGrowth :
      ∀ t : ℝ, 0 < t → t < 1 →
        ∃ N : ℕ, ∀ j ≥ N,
          t ^ fourThirds ≤
            sSup ((fun x => |V j x|) '' B t) := by

    intro t ht ht1

    obtain ⟨N, hN⟩ :=
      hqSmall (t / 2) (by positivity)

    refine ⟨N, ?_⟩

    intro j hj

    have hd : dist (Q' j) 0 < t / 2 := by
      simpa [B, Metric.mem_ball, dist_zero_right]
        using hN j hj

    have hd' : 2 * dist (q (φ j)) 0 ≤ t := by

      change 2 * dist (Q' j) 0 ≤ t

      linarith

    change
      t ^ fourThirds ≤
        sSup ((fun x => |v (φ j) x|) '' B t)

    exact hgrowth (φ j) t ht ht1.le hd'

  have hVabs :
      ∀ j : ℕ, ∀ x ∈ B 1, |V j x| ≤ 1 :=
    fun j => habs (φ j)

  have hwgrowth : LowerGrowth w :=
    first_crossing_lower_growth_limit
      V w hVabs hconv heventualGrowth

  -- Assemble the final blow-up object.

  exact ⟨{
    v := w
    seq := V
    q := Q'
    harmonic := hw
    zero := hwzero
    growth := hwgrowth
    seqHarmonic := fun j => hv (φ j)
    seqOsc := fun j => hosc (φ j)
    qNonzero := fun j => hq (φ j)
    qSmall := hqSmall
    convergence := hconv
    divergent := hdivergent
  }⟩


#print axioms first_crossing_lower_growth_limit
#print axioms first_crossing_compactness_verified

end PlanarC43

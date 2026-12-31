import PlanarC43.Definitions

namespace PlanarC43

/-- Scalar first-crossing lemma. No monotonicity
    of Θ is assumed. -/
theorem first_crossing (Θ : ℝ → ℝ) (a b K : ℝ)
    (hab : a ≤ b) (hc : Continuous Θ)
    (ha : K < Θ a) (hb : Θ b < K) :
    ∃ r ∈ Set.Icc a b, Θ r = K ∧
      ∀ t ∈ Set.Icc a r, K ≤ Θ t := by
  let S : Set ℝ := Set.Icc a b ∩ {x | Θ x = K}
  have hS : IsCompact S :=
    isCompact_Icc.inter_right
      (isClosed_eq hc continuous_const)
  have hne : S.Nonempty := by
    have hmem : -K ∈ Set.Icc (-Θ a) (-Θ b) :=
      ⟨by linarith, by linarith⟩
    obtain ⟨x, hx, heq⟩ :=
      intermediate_value_Icc hab hc.neg.continuousOn hmem
    change -Θ x = -K at heq
    have heq' : Θ x = K := by
      linarith only [heq]
    exact ⟨x, hx, heq'⟩
  obtain ⟨r, hr⟩ := hS.exists_isLeast hne
  have hrab : r ∈ Set.Icc a b := hr.1.1
  have hre : Θ r = K := hr.1.2
  refine ⟨r, hrab, hre, ?_⟩
  intro t ht
  by_contra hn
  have hlt : Θ t < K := lt_of_not_ge hn
  have hmem : -K ∈ Set.Icc (-Θ a) (-Θ t) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨x, hx, heq⟩ :=
    intermediate_value_Icc ht.1 hc.neg.continuousOn hmem
  change -Θ x = -K at heq
  have hex : Θ x = K := by
    linarith only [heq]
  have hxS : x ∈ S :=
    ⟨⟨hx.1, le_trans hx.2
      (le_trans ht.2 hrab.2)⟩, hex⟩
  have hmin : r ≤ x := hr.2 hxS
  have htx : t = r :=
    le_antisymm ht.2 (le_trans hmin hx.2)
  rw [htx, hre] at hlt
  exact (lt_irrefl K) hlt

end PlanarC43

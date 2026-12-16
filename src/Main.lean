-- Modified from the compact edition by specialising the endgame to ordinary RH.
import New.Main

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module

/-- Only the unit character modulo one is required. Keep the arithmetic proof
parametric during elaboration, then apply it at (1, 1) before the reflection step. -/
private theorem rightOfHalf :
    ∀ ρ : ℂ, 1 / 2 < ρ.re → ((1 : DirichletCharacter ℂ 1) ≠ 1 ∨ ρ ≠ 1) →
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) ρ ≠ 0 := by
  refine (show ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 from ?_) 1 1
  exact fun q _ χ ρ hρ pole zero ↦ by
    -- `51` gives `ε < 1 / 100` and `8 ε + 1 / 2 < re ρ`
    set ε := (ρ.re ⊓ 1 - 2⁻¹) / 51
    -- pass to the modulus `N₀ = 18480 q` and the class `N₀ / 2 - 1`, whose square is `1`
    have induced : entireL (χ.changeLevel (dvd_mul_left q 18480)) ρ = 0 := by
      rw [entireL]
      grind [LFunction_changeLevel, changeLevel_eq_one_iff]
    refine entireL_ne_zero_of_primeError_le (β := 8 * ε + 2⁻¹) (by grind)
      (.of_mul_eq_one (9240 * q - 1) (by grind [natCast_self (18480 * q)]) :
      IsUnit (9240 * q - 1 : ZMod (_ * q))) (fun d h ↦ ?_) ρ (by grind) _ induced
    -- each prime `d` of the class gives parameters, and `eventually_primeError_le_rpow` is the bound
    -- that is asked for
    let P := mk _ d ⟨q, rfl⟩ d.2 (by
      simp [← natCast_eq_zero_iff, h]; norm_cast; simp [↓natCast_eq_zero_iff, ← mul_assoc,
        mul_dvd_mul_iff_right])
    exact ⟨⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩,
      eventually_primeError_le_rpow P (by grind)⟩

/-- Reflect a putative zero in the critical line and exclude the gamma poles. -/
theorem riemannHypothesis : RiemannHypothesis := fun s ↦ by
  obtain _ := rightOfHalf s, rightOfHalf (1 - s), @Nat.or_exists_add_one, riemannZeta_zero
  simp_all
  grind [riemannZeta_def_of_ne_zero, completedRiemannZeta_one_sub, Complex.Gammaℝ_eq_zero_iff]

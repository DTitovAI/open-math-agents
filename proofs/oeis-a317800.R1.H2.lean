import OMAReductions.R_oeis_a317800_R1

-- Credit: @DTitovAI
-- The coefficient computations for the odd and even parts follow the reduction.

open PowerSeries OMA.S_oeis_a317800 in
theorem OMA.solution : OMA.R_oeis_a317800_R1.H2 := by
  classical
  intro L hL
  dsimp only
  obtain ⟨a₀, a₁, evenEq, inverseEq⟩ := hL
  let U : PowerSeries ℤ := mk fun k => if Even k then 0 else coeff k L
  let V : PowerSeries ℤ := L - U
  let ρ := Int.castRingHom (ZMod 2)
  let F := map ρ L
  let S := map ρ U
  have hu : map (Int.castRingHom ℚ) U = oddPart (map (Int.castRingHom ℚ) L) := by
    ext k
    by_cases hk : Even k <;> simp [U, oddPart, hk]
  have hv : map (Int.castRingHom ℚ) V = evenPart (map (Int.castRingHom ℚ) L) := by
    ext k
    by_cases hk : Even k <;> simp [V, U, evenPart, hk]
  have iz₀ : coeff 0 L = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map] at a₀
    change ((coeff 0 L : ℤ) : ℚ) = 0 at a₀
    exact_mod_cast a₀
  have iz₁ : coeff 1 L = 1 := by
    rw [coeff_map] at a₁
    change ((coeff 1 L : ℤ) : ℚ) = 1 at a₁
    exact_mod_cast a₁
  have f₀ : F.constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [F, iz₀]
  have s₀ : S.constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [S, U]
  have sn : S ≠ 0 := by
    intro hz
    have e := congrArg (coeff (R := ZMod 2) 1) hz
    simp [S, U, iz₁] at e
  let _ : CharP (MvPowerSeries Unit (ZMod 2)) 2 :=
    charP_of_injective_ringHom MvPowerSeries.C_injective 2
  have twoZero : (2 : PowerSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
  have ez : V = U ^ 2 * (1 + 2 * V) := by
    apply map_injective (Int.castRingHom ℚ) Int.cast_injective
    simpa only [map_mul, map_pow, map_add, map_one, map_ofNat, hu, hv] using evenEq
  have hs : F = S + S ^ 2 := by
    have e2 := congrArg (map ρ) ez
    simp only [V, map_sub, map_mul, map_pow, map_add, map_one, map_ofNat] at e2
    change F - S = S ^ 2 * (1 + 2 * (F - S)) at e2
    rw [twoZero, zero_mul, add_zero, mul_one] at e2
    exact eq_add_of_sub_eq' e2
  have hd : X * derivative (ZMod 2) F = S := by
    ext k
    cases k with
    | zero => simpa [coeff_zero_eq_constantCoeff] using s₀.symm
    | succ k =>
      rw [coeff_succ_X_mul, coeff_derivative]
      by_cases hk : Even (k + 1)
      · have hk' := hk
        obtain ⟨j, hj⟩ := hk'
        have hz : (k : ZMod 2) + 1 = 0 := by
          rw [← Nat.cast_one (R := ZMod 2), ← Nat.cast_add, hj, Nat.cast_add,
            CharTwo.add_self_eq_zero]
        simp [S, U, hk, hz]
      · obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hk
        have ho : (k : ZMod 2) + 1 = 1 := by
          rw [← Nat.cast_one (R := ZMod 2), ← Nat.cast_add, hj]
          simp [Nat.cast_add, Nat.cast_mul, CharTwo.two_eq_zero]
        simp [S, U, F, hk, ho]
  have g₀ : (U - V).constantCoeff = 0 := by
    have l0 : PowerSeries.constantCoeff L = 0 := by
      simpa only [coeff_zero_eq_constantCoeff] using iz₀
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [U, V, l0]
  have mapSubst {R : Type} [CommRing R] (f : ℤ →+* R) :
      map f (subst (U - V) L) = subst (map f (U - V)) (map f L) :=
    map_subst (h := f) (HasSubst.of_constantCoeff_zero' g₀) L
  have involZ : subst (U - V) L = X := by
    apply map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [mapSubst, map_X, map_sub, hu, hv]
    exact inverseEq
  have g2 : map ρ (U - V) = F := by
    simp only [V, map_sub]
    change S - (F - S) = F
    rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_comm F S, ← add_assoc,
      CharTwo.add_self_eq_zero, zero_add]
  have invol : subst F F = X := by
    have hh := congrArg (map ρ) involZ
    change map ρ (subst (U - V) L) = map ρ (X : PowerSeries ℤ) at hh
    rw [mapSubst, g2, map_X] at hh
    exact hh
  let T := subst F S
  have hf : HasSubst F := HasSubst.of_constantCoeff_zero' f₀
  have hT : T + T ^ 2 = X := by
    change subst F S + (subst F S) ^ 2 = X
    rwa [← subst_pow hf, ← subst_add hf, ← hs]
  have sqDeriv (P : PowerSeries (ZMod 2)) : derivative (ZMod 2) (P ^ 2) = 0 := by
    rw [derivative_pow]
    change (2 : PowerSeries (ZMod 2)) * _ * _ = 0
    rw [twoZero, zero_mul, zero_mul]
  have hDT : derivative (ZMod 2) T = 1 := by
    simpa only [map_add, sqDeriv, add_zero, derivative_X]
      using congrArg (derivative (ZMod 2)) hT
  have hDS : X * derivative (ZMod 2) S = S := by
    rw [hs, map_add, sqDeriv, add_zero] at hd
    exact hd
  have hEval : F * subst F (derivative (ZMod 2) S) = T := by
    simpa only [subst_mul hf, subst_X hf] using congrArg (subst F) hDS
  have hChain : subst F (derivative (ZMod 2) S) * derivative (ZMod 2) F = 1 := by
    simpa only [T, derivative_subst hf] using hDT
  have hProduct : X * F = T * S := calc
    X * F = (subst F (derivative (ZMod 2) S) * derivative (ZMod 2) F) * (X * F) := by
      rw [hChain, one_mul]
    _ = (F * subst F (derivative (ZMod 2) S)) * (X * derivative (ZMod 2) F) := by ring
    _ = T * S := by rw [hEval, hd]
  have hForm : T = X * (1 + S) := by
    apply mul_right_cancel₀ sn
    rw [← hProduct, hs]
    ring
  have hSquare : T ^ 2 = X * S := by
    calc
      T ^ 2 = X - T := by rw [← hT, add_sub_cancel_left]
      _ = X * S := by
        rw [CharTwo.sub_eq_add, hForm, mul_add, mul_one, ← add_assoc,
          CharTwo.add_self_eq_zero, zero_add]
  refine ⟨T ^ 2, ?_, ?_, ?_⟩
  · have ht₀ : PowerSeries.constantCoeff T = 0 := constantCoeff_subst_eq_zero f₀ S s₀
    simp [ht₀]
  · have squared : (T + T ^ 2) ^ 2 = (X : PowerSeries (ZMod 2)) ^ 2 :=
      congrArg (fun P => P ^ 2) hT
    rwa [CharTwo.add_sq] at squared
  · have hinv : subst F T = S := by
      change subst F (subst F S) = S
      rw [subst_comp_subst_apply hf hf, invol, X_subst]
    change subst F (T ^ 2) = derivative (ZMod 2) F * T ^ 2
    rw [subst_pow hf, hinv, hSquare, ← mul_assoc,
      mul_comm (derivative (ZMod 2) F) X, hd, pow_two]

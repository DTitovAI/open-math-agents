import OMAReductions.R_oeis_a334194_R1

-- Credit: @DTitovAI

private def leftGap (n : ℕ) : ℕ :=
  ((List.range 15).find? fun d => decide (0 < d ∧ (n - d).Prime)).getD 0

private def rightGap (n : ℕ) : ℕ :=
  ((List.range 15).find? fun d => decide (0 < d ∧ (n + d).Prime)).getD 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem nearby : ∀ i : Fin 248, let n := i.val + 3
    n ≠ 7 → n ≠ 23 → 0 < leftGap n ∧ 0 < rightGap n ∧
      (n - leftGap n).Prime ∧ (n + rightGap n).Prime ∧ leftGap n * rightGap n < n := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a334194_R1.H1 := by
  intro n hn hlo h7 h23 p q _ _ hpn hnq hleft hright
  let i : Fin 248 := ⟨n - 3, by omega⟩
  have hi : i.val + 3 = n := by dsimp [i]; omega
  have cert := nearby i
  dsimp only at cert
  rw [hi] at cert
  obtain ⟨hl, hr, pl, pr, hprod⟩ := cert h7 h23
  have h₁ : n - leftGap n ≤ p := by
    by_contra! h
    exact hleft _ h (by omega) pl
  have h₂ : q ≤ n + rightGap n := by
    by_contra! h
    exact hright _ (by omega) h pr
  exact lt_of_le_of_lt (Nat.mul_le_mul (show n - p ≤ leftGap n by omega)
    (show q - n ≤ rightGap n by omega)) hprod


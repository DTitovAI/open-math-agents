import OMAReductions.R_oeis_a282290_R1

-- Credit: @DTitovAI
open OMA.S_oeis_a282290

private def shift : Fin 5 → ℕ := ![4, 8, 9, 16, 25]

private theorem proper_shift : ∀ j, IsProperPrimePow (shift j) := by
  decide +kernel

-- These five shifts suffice throughout the interval [9, 200].
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem cover : ∀ i : Fin 192, ∃ j : Fin 5,
    shift j ≤ i.val + 9 ∧ IsSquarefreeGtOne (i.val + 9 - shift j) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a282290_R1.H1 := by
  intro n hn hmin
  let i : Fin 192 := ⟨n - 9, by omega⟩
  obtain ⟨j, hj, hsq⟩ := cover i
  have hi : i.val + 9 = n := by dsimp [i]; omega
  rw [hi] at hj hsq
  unfold a
  exact Finset.card_pos.mpr ⟨shift j, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), proper_shift j, hsq⟩⟩

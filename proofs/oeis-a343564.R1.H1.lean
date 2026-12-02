import OMAReductions.R_oeis_a343564_R1

-- Credit: @DTitovAI
open OMA.S_oeis_a343564

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cutoff : ∀ i : Fin 120, a (i.val + 1) ≤ i.val + 1 ↔
    i.val + 1 ∈ ({1, 2, 3, 5, 7, 11, 19, 31} : Finset ℕ) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a343564_R1.H1 := by
  intro n hmax hmin
  let i : Fin 120 := ⟨n - 1, by omega⟩
  have hi : i.val + 1 = n := by dsimp [i]; omega
  simpa only [hi] using cutoff i


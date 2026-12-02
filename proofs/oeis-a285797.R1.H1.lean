import OMAReductions.R_oeis_a285797_R1

-- Credit: @DTitovAI
open OMA.S_oeis_a285797

private def summand : Fin 11 → ℕ := ![5, 110, 19, 30, 3, 11, 66, 2, 17, 23, 7]

private instance (a : ℕ) : Decidable (IsOddDistinctPrimeProduct a) := by
  unfold IsOddDistinctPrimeProduct
  infer_instance

private theorem valid_summand : ∀ j, IsOddDistinctPrimeProduct (summand j) := by
  decide +kernel

-- For each integer in [58, 300], at least one of the eleven summands has
-- a squarefree complement with an odd number of distinct prime factors.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cover : ∀ i : Fin 243, ∃ j : Fin 11,
    summand j ≤ i.val + 58 ∧ IsOddDistinctPrimeProduct (i.val + 58 - summand j) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a285797_R1.H1 := by
  intro n hn hlo
  let i : Fin 243 := ⟨n - 58, by omega⟩
  obtain ⟨j, hj, hcomp⟩ := cover i
  have hi : i.val + 58 = n := by dsimp [i]; omega
  rw [hi] at hj hcomp
  exact ⟨summand j, n - summand j, valid_summand j, hcomp, by omega⟩


import OMAReductions.R_oeis_a387760_R2
import Mathlib

theorem OMA.solution : OMA.R_oeis_a387760_R2.H1 := by
  intro k _hk hkmod hprimes
  obtain ⟨t, rfl⟩ : ∃ t, k = 4 * t := ⟨k / 4, by omega⟩
  have hmod : 3 ^ (4 * t) % 5 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    norm_num
  have hdvd : 5 ∣ 64 * 3 ^ (4 * t) + 1 := by omega
  have hbig : 5 < 64 * 3 ^ (4 * t) + 1 := by
    have : 64 ≤ 64 * 3 ^ (4 * t) := Nat.le_mul_of_pos_right 64 (by positivity)
    omega
  exact Nat.not_prime_of_dvd_of_lt hdvd (by norm_num) hbig hprimes.2

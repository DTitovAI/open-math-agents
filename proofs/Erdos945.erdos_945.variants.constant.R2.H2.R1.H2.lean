import OMAReductions.R_Erdos945_erdos_945_variants_constant_R2_H2_R1
import Mathlib.Combinatorics.Additive.Corner.Roth

-- Credit: @DTitovAI

open Finset Filter in
theorem OMA.solution : OMA.R_Erdos945_erdos_945_variants_constant_R2_H2_R1.H2 := by
  have eventual := (Asymptotics.isLittleO_iff.mp rothNumberNat_isLittleO_id)
    (by norm_num : 0 < (1 : ℝ) / 16)
  obtain ⟨K, bound⟩ := eventually_atTop.mp eventual
  refine ⟨K, ?_⟩
  intro n k hk s inInterval dense
  by_contra noProgression
  have free : ThreeAPFree (s : Set ℕ) := by
    apply threeAPFree_iff_eq_right.mpr
    intro a ha b hb c hc midpoint
    rcases lt_trichotomy a c with hac | hac | hca
    · exfalso
      apply noProgression
      refine ⟨a, b - a, by omega, ha, ?_, ?_⟩
      · rwa [show a + (b - a) = b by omega]
      · rwa [show a + 2 * (b - a) = c by omega]
    · exact hac
    · exfalso
      apply noProgression
      refine ⟨c, b - c, by omega, hc, ?_, ?_⟩
      · rwa [show c + (b - c) = b by omega]
      · rwa [show c + 2 * (b - c) = a by omega]
  have interval : s ⊆ Ico (n + 1) (n + 16 * k + 1) := by
    intro x hx
    obtain ⟨lower, upper⟩ := mem_Ioc.mp (inInterval hx)
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have cardBound := free.le_addRothNumber interval
  rw [addRothNumber_Ico, show n + 16 * k + 1 - (n + 1) = 16 * k by omega] at cardBound
  have rothBound : (rothNumberNat (16 * k) : ℝ) ≤ (1 / 16 : ℝ) * ((16 * k : ℕ) : ℝ) := by
    simpa only [RCLike.norm_natCast] using bound (16 * k) (by omega)
  have cardReal : (s.card : ℝ) ≤ (rothNumberNat (16 * k) : ℝ) := by exact_mod_cast cardBound
  have denseReal : (k : ℝ) < (s.card : ℝ) := by exact_mod_cast dense
  push_cast at rothBound
  linarith

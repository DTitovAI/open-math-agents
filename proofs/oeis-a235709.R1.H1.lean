import OMAReductions.R_oeis_a235709_R1

-- Credit: @DTitovAI

-- On this range it suffices to look for q ≤ 23 and a square root x ≤ 294.
set_option maxRecDepth 4096 in
private theorem bounded_witnesses :
    ∀ p : Fin 701, p.val.Prime → 7 < p.val →
      ∃ q : Fin 24, q.val.Prime ∧ q.val < p.val ∧
        ¬ p.val ∣ 2 ^ q.val - 1 ∧
        ∃ x : Fin 295, x.val ^ 2 ≡ 2 ^ q.val - 1 [MOD p.val] := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a235709_R1.H1 := by
  intro p hp hprime hseven
  obtain ⟨q, hq, hlt, hn, x, hx⟩ :=
    bounded_witnesses ⟨p, by omega⟩ hprime hseven
  exact ⟨q.val, hq, hlt, hn, x.val, hx⟩

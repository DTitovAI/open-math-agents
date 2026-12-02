import OMAReductions.R_oeis_a284343_R1

-- Credit: @DTitovAI

-- Each triple supplies all numbers given by adding a fourth square.
private def triples : List (ℕ × ℕ × ℕ) := [
  (0,0,0), (0,1,1), (0,2,2), (1,0,2), (0,3,3), (1,1,3), (2,4,8),
  (2,1,5), (2,3,7), (0,4,4), (0,5,5), (2,0,4), (0,6,6), (3,3,9),
  (0,7,7), (1,2,4), (1,6,8), (2,2,6), (1,3,5), (3,0,6), (3,1,7),
  (1,1,2), (2,1,1), (1,0,0), (2,3,3), (2,3,5), (0,8,8), (1,1,1),
  (1,2,2), (1,5,7), (2,0,0), (2,3,6), (3,2,8), (4,3,7), (1,3,4),
  (2,2,2), (2,5,9), (4,2,2), (4,4,4), (1,2,3), (1,3,3), (1,6,7),
  (2,0,3), (2,2,4), (2,4,4), (2,5,7), (2,6,8), (3,0,4), (3,2,4),
  (3,5,10), (4,6,6), (8,4,4)]

private def fits (c n : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  let (x, y, z) := t
  let s := x ^ 2 + y ^ 2 + z ^ 2
  let v := (c : ℤ) * (2 * (x : ℤ) + y - z)
  decide (y ≤ z ∧ s + (n - s).sqrt ^ 2 = n ∧ (v = 0 ∨ v = 1 ∨ v = 8 ∨ v = 64))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem coverage : ∀ i : Fin 151,
    triples.any (fits 1 i.val) = true ∧ triples.any (fits 2 i.val) = true ∧
    triples.any (fits 4 i.val) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a284343_R1.H1 := by
  intro c hc n hn
  have h := coverage (⟨n, by omega⟩ : Fin 151)
  have ha : triples.any (fits c n) = true := by
    rcases hc with rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  obtain ⟨⟨x, y, z⟩, _, hit⟩ := List.any_eq_true.mp ha
  simp only [fits, decide_eq_true_eq] at hit
  obtain ⟨hyz, hsum, hval⟩ := hit
  refine ⟨x, y, z, (n - (x ^ 2 + y ^ 2 + z ^ 2)).sqrt, hyz, hsum, ?_⟩
  rcases hval with h0 | h1 | h8 | h64
  · exact Or.inl h0
  · exact Or.inr ⟨0, h1.trans (by decide)⟩
  · exact Or.inr ⟨1, h8.trans (by decide)⟩
  · exact Or.inr ⟨2, h64.trans (by decide)⟩

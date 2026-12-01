import OMAReductions.R_oeis_a365994_R1

open OMA.S_oeis_a365994
open scoped Pointwise

/-
The finite certificates below specify prime factorizations for the values
visited by the trajectories. The kernel checks the actual minimum successor
using the divisors reconstructed from each factorization.
-/

private def factorProduct : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: fs => p ^ e * factorProduct fs

private def factorDivisors : List (ℕ × ℕ) → Finset ℕ
  | [] => {1}
  | (p, e) :: fs => ((Finset.range (e + 1)).image (p ^ ·)) * factorDivisors fs

private theorem divisorsOfFactors (fs : List (ℕ × ℕ))
    (hp : ∀ f ∈ fs, f.1.Prime) : (factorProduct fs).divisors = factorDivisors fs := by
  induction fs with
  | nil => exact Nat.divisors_one
  | cons f fs ih =>
    obtain ⟨p, e⟩ := f
    rw [factorProduct, factorDivisors, Nat.divisors_mul,
      Nat.divisors_prime_pow (hp (p, e) (List.mem_cons_self ..)),
      ih (fun f hf => hp f (List.mem_cons_of_mem _ hf)), Finset.map_eq_image]
    rfl

private theorem primeDvdFactors {q : ℕ} (hq : q.Prime) (fs : List (ℕ × ℕ))
    (hp : ∀ f ∈ fs, f.1.Prime) (hd : q ∣ factorProduct fs) :
    ∃ f ∈ fs, q = f.1 := by
  induction fs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons f fs ih =>
    obtain ⟨p, e⟩ := f
    rw [factorProduct] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · exact ⟨(p, e), List.mem_cons_self ..,
        (Nat.prime_dvd_prime_iff_eq hq (hp (p, e) (List.mem_cons_self ..))).mp
          (hq.dvd_of_dvd_pow hd)⟩
    · obtain ⟨f, hf, he⟩ := ih (fun f hf => hp f (List.mem_cons_of_mem _ hf)) hd
      exact ⟨f, List.mem_cons_of_mem _ hf, he⟩

/-- Lucas certificates for primes that would be expensive to check by trial division. -/
private theorem primeViaLucas (p a : ℕ) (fs : List (ℕ × ℕ))
    (hprod : factorProduct fs = p - 1) (hprimes : ∀ f ∈ fs, f.1.Prime)
    (hpow : (a : ZMod p) ^ (p - 1) = 1)
    (hchecks : ∀ f ∈ fs, (a : ZMod p) ^ ((p - 1) / f.1) ≠ 1) : p.Prime := by
  refine lucas_primality p (a : ZMod p) hpow ?_
  intro q hq hd
  obtain ⟨f, hf, rfl⟩ := primeDvdFactors hq fs hprimes (hprod.symm ▸ hd)
  exact hchecks f hf

private def candidateSuccessors (k : ℕ) (divisors : Finset ℕ) : Finset ℕ :=
  (divisors.filter (fun d => zeroFree d ∧ zeroFree (k / d))).image
    (fun d => d * 10 ^ ((Nat.digits 10 (k / d)).length + 1) + k / d)

private def smallestSuccessor (k : ℕ) (divisors : Finset ℕ) : Option ℕ :=
  let candidates := candidateSuccessors k divisors
  if h : candidates.Nonempty then some (candidates.min' h) else none

private def ReachesStop (n : ℕ) : Prop :=
  ∃ m : ℕ, succs (step^[m] n) = ∅

private theorem certifiedStop (k : ℕ) (fs : List (ℕ × ℕ))
    (hprod : factorProduct fs = k) (hprimes : ∀ f ∈ fs, f.1.Prime)
    (h : smallestSuccessor k (factorDivisors fs) = none) : ReachesStop k := by
  have hd : k.divisors = factorDivisors fs := hprod ▸ divisorsOfFactors fs hprimes
  have hc : candidateSuccessors k (factorDivisors fs) = succs k := by rw [← hd]; rfl
  unfold smallestSuccessor at h
  rw [hc] at h
  refine ⟨0, ?_⟩
  change succs k = ∅
  by_contra hn
  have hn' := Finset.nonempty_iff_ne_empty.mpr hn
  simp [hn'] at h

private theorem certifiedStep (k next : ℕ) (fs : List (ℕ × ℕ))
    (hprod : factorProduct fs = k) (hprimes : ∀ f ∈ fs, f.1.Prime)
    (h : smallestSuccessor k (factorDivisors fs) = some next)
    (hnext : ReachesStop next) : ReachesStop k := by
  have hd : k.divisors = factorDivisors fs := hprod ▸ divisorsOfFactors fs hprimes
  have hc : candidateSuccessors k (factorDivisors fs) = succs k := by rw [← hd]; rfl
  unfold smallestSuccessor at h
  rw [hc] at h
  have heq : step k = next := by
    by_cases hn : (succs k).Nonempty
    · simpa [step, hn] using h
    · simp [hn] at h
  obtain ⟨m, hm⟩ := hnext
  exact ⟨m + 1, by rwa [Function.iterate_succ_apply, heq]⟩


/- Primality certificates, ordered so each Lucas test uses earlier primes. -/
private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_37 : Nat.Prime 37 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_67 : Nat.Prime 67 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_89 : Nat.Prime 89 := by norm_num
private theorem prime_97 : Nat.Prime 97 := by norm_num
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_109 : Nat.Prime 109 := by norm_num
private theorem prime_113 : Nat.Prime 113 := by norm_num
private theorem prime_127 : Nat.Prime 127 := by norm_num
private theorem prime_131 : Nat.Prime 131 := by norm_num
private theorem prime_137 : Nat.Prime 137 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num
private theorem prime_149 : Nat.Prime 149 := by norm_num
private theorem prime_151 : Nat.Prime 151 := by norm_num
private theorem prime_157 : Nat.Prime 157 := by norm_num
private theorem prime_163 : Nat.Prime 163 := by norm_num
private theorem prime_167 : Nat.Prime 167 := by norm_num
private theorem prime_173 : Nat.Prime 173 := by norm_num
private theorem prime_179 : Nat.Prime 179 := by norm_num
private theorem prime_181 : Nat.Prime 181 := by norm_num
private theorem prime_191 : Nat.Prime 191 := by norm_num
private theorem prime_193 : Nat.Prime 193 := by norm_num
private theorem prime_197 : Nat.Prime 197 := by norm_num
private theorem prime_199 : Nat.Prime 199 := by norm_num
private theorem prime_211 : Nat.Prime 211 := by norm_num
private theorem prime_223 : Nat.Prime 223 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_229 : Nat.Prime 229 := by norm_num
private theorem prime_233 : Nat.Prime 233 := by norm_num
private theorem prime_239 : Nat.Prime 239 := by norm_num
private theorem prime_241 : Nat.Prime 241 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem prime_257 : Nat.Prime 257 := by norm_num
private theorem prime_263 : Nat.Prime 263 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_281 : Nat.Prime 281 := by norm_num
private theorem prime_283 : Nat.Prime 283 := by norm_num
private theorem prime_293 : Nat.Prime 293 := by norm_num
private theorem prime_307 : Nat.Prime 307 := by norm_num
private theorem prime_311 : Nat.Prime 311 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_317 : Nat.Prime 317 := by norm_num
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_353 : Nat.Prime 353 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_367 : Nat.Prime 367 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_379 : Nat.Prime 379 := by norm_num
private theorem prime_383 : Nat.Prime 383 := by norm_num
private theorem prime_397 : Nat.Prime 397 := by norm_num
private theorem prime_409 : Nat.Prime 409 := by norm_num
private theorem prime_421 : Nat.Prime 421 := by norm_num
private theorem prime_431 : Nat.Prime 431 := by norm_num
private theorem prime_433 : Nat.Prime 433 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_443 : Nat.Prime 443 := by norm_num
private theorem prime_449 : Nat.Prime 449 := by norm_num
private theorem prime_457 : Nat.Prime 457 := by norm_num
private theorem prime_479 : Nat.Prime 479 := by norm_num
private theorem prime_491 : Nat.Prime 491 := by norm_num
private theorem prime_509 : Nat.Prime 509 := by norm_num
private theorem prime_523 : Nat.Prime 523 := by norm_num
private theorem prime_541 : Nat.Prime 541 := by norm_num
private theorem prime_547 : Nat.Prime 547 := by norm_num
private theorem prime_563 : Nat.Prime 563 := by norm_num
private theorem prime_571 : Nat.Prime 571 := by norm_num
private theorem prime_577 : Nat.Prime 577 := by norm_num
private theorem prime_599 : Nat.Prime 599 := by norm_num
private theorem prime_607 : Nat.Prime 607 := by norm_num
private theorem prime_613 : Nat.Prime 613 := by norm_num
private theorem prime_617 : Nat.Prime 617 := by norm_num
private theorem prime_619 : Nat.Prime 619 := by norm_num
private theorem prime_631 : Nat.Prime 631 := by norm_num
private theorem prime_647 : Nat.Prime 647 := by norm_num
private theorem prime_653 : Nat.Prime 653 := by norm_num
private theorem prime_683 : Nat.Prime 683 := by norm_num
private theorem prime_709 : Nat.Prime 709 := by norm_num
private theorem prime_719 : Nat.Prime 719 := by norm_num
private theorem prime_743 : Nat.Prime 743 := by norm_num
private theorem prime_761 : Nat.Prime 761 := by norm_num
private theorem prime_773 : Nat.Prime 773 := by norm_num
private theorem prime_787 : Nat.Prime 787 := by norm_num
private theorem prime_797 : Nat.Prime 797 := by norm_num
private theorem prime_809 : Nat.Prime 809 := by norm_num
private theorem prime_821 : Nat.Prime 821 := by norm_num
private theorem prime_823 : Nat.Prime 823 := by norm_num
private theorem prime_827 : Nat.Prime 827 := by norm_num
private theorem prime_853 : Nat.Prime 853 := by norm_num
private theorem prime_863 : Nat.Prime 863 := by norm_num
private theorem prime_881 : Nat.Prime 881 := by norm_num
private theorem prime_907 : Nat.Prime 907 := by norm_num
private theorem prime_919 : Nat.Prime 919 := by norm_num
private theorem prime_947 : Nat.Prime 947 := by norm_num
private theorem prime_953 : Nat.Prime 953 := by norm_num
private theorem prime_991 : Nat.Prime 991 := by norm_num
private theorem prime_1009 : Nat.Prime 1009 := by norm_num
private theorem prime_1013 : Nat.Prime 1013 := by norm_num
private theorem prime_1019 : Nat.Prime 1019 := by norm_num
private theorem prime_1021 : Nat.Prime 1021 := by norm_num
private theorem prime_1031 : Nat.Prime 1031 := by norm_num
private theorem prime_1033 : Nat.Prime 1033 := by norm_num
private theorem prime_1039 : Nat.Prime 1039 := by norm_num
private theorem prime_1051 : Nat.Prime 1051 := by norm_num
private theorem prime_1061 : Nat.Prime 1061 := by norm_num
private theorem prime_1063 : Nat.Prime 1063 := by norm_num
private theorem prime_1069 : Nat.Prime 1069 := by norm_num
private theorem prime_1087 : Nat.Prime 1087 := by norm_num
private theorem prime_1091 : Nat.Prime 1091 := by norm_num
private theorem prime_1093 : Nat.Prime 1093 := by norm_num
private theorem prime_1097 : Nat.Prime 1097 := by norm_num
private theorem prime_1109 : Nat.Prime 1109 := by norm_num
private theorem prime_1213 : Nat.Prime 1213 := by norm_num
private theorem prime_1217 : Nat.Prime 1217 := by norm_num
private theorem prime_1231 : Nat.Prime 1231 := by norm_num
private theorem prime_1249 : Nat.Prime 1249 := by norm_num
private theorem prime_1277 : Nat.Prime 1277 := by norm_num
private theorem prime_1279 : Nat.Prime 1279 := by norm_num
private theorem prime_1283 : Nat.Prime 1283 := by norm_num
private theorem prime_1289 : Nat.Prime 1289 := by norm_num
private theorem prime_1297 : Nat.Prime 1297 := by norm_num
private theorem prime_1301 : Nat.Prime 1301 := by norm_num
private theorem prime_1319 : Nat.Prime 1319 := by norm_num
private theorem prime_1327 : Nat.Prime 1327 := by norm_num
private theorem prime_1373 : Nat.Prime 1373 := by norm_num
private theorem prime_1399 : Nat.Prime 1399 := by norm_num
private theorem prime_1427 : Nat.Prime 1427 := by norm_num
private theorem prime_1429 : Nat.Prime 1429 := by norm_num
private theorem prime_1433 : Nat.Prime 1433 := by norm_num
private theorem prime_1451 : Nat.Prime 1451 := by norm_num
private theorem prime_1489 : Nat.Prime 1489 := by norm_num
private theorem prime_1499 : Nat.Prime 1499 := by norm_num
private theorem prime_1553 : Nat.Prime 1553 := by norm_num
private theorem prime_1559 : Nat.Prime 1559 := by norm_num
private theorem prime_1583 : Nat.Prime 1583 := by norm_num
private theorem prime_1607 : Nat.Prime 1607 := by norm_num
private theorem prime_1609 : Nat.Prime 1609 := by norm_num
private theorem prime_1613 : Nat.Prime 1613 := by norm_num
private theorem prime_1621 : Nat.Prime 1621 := by norm_num
private theorem prime_1669 : Nat.Prime 1669 := by norm_num
private theorem prime_1721 : Nat.Prime 1721 := by norm_num
private theorem prime_1723 : Nat.Prime 1723 := by norm_num
private theorem prime_1753 : Nat.Prime 1753 := by norm_num
private theorem prime_1777 : Nat.Prime 1777 := by norm_num
private theorem prime_1801 : Nat.Prime 1801 := by norm_num
private theorem prime_1993 : Nat.Prime 1993 := by norm_num
private theorem prime_2017 : Nat.Prime 2017 := by norm_num
private theorem prime_2053 : Nat.Prime 2053 := by norm_num
private theorem prime_2083 : Nat.Prime 2083 := by norm_num
private theorem prime_2089 : Nat.Prime 2089 := by norm_num
private theorem prime_2131 : Nat.Prime 2131 := by norm_num
private theorem prime_2153 : Nat.Prime 2153 := by norm_num
private theorem prime_2203 : Nat.Prime 2203 := by norm_num
private theorem prime_2251 : Nat.Prime 2251 := by norm_num
private theorem prime_2281 : Nat.Prime 2281 := by norm_num
private theorem prime_2293 : Nat.Prime 2293 := by norm_num
private theorem prime_2309 : Nat.Prime 2309 := by norm_num
private theorem prime_2339 : Nat.Prime 2339 := by norm_num
private theorem prime_2437 : Nat.Prime 2437 := by norm_num
private theorem prime_2447 : Nat.Prime 2447 := by norm_num
private theorem prime_2477 : Nat.Prime 2477 := by norm_num
private theorem prime_2549 : Nat.Prime 2549 := by norm_num
private theorem prime_2591 : Nat.Prime 2591 := by norm_num
private theorem prime_2593 : Nat.Prime 2593 := by norm_num
private theorem prime_2609 : Nat.Prime 2609 := by norm_num
private theorem prime_2657 : Nat.Prime 2657 := by norm_num
private theorem prime_2711 : Nat.Prime 2711 := by norm_num
private theorem prime_2791 : Nat.Prime 2791 := by norm_num
private theorem prime_2917 : Nat.Prime 2917 := by norm_num
private theorem prime_2927 : Nat.Prime 2927 := by norm_num
private theorem prime_2957 : Nat.Prime 2957 := by norm_num
private theorem prime_3001 : Nat.Prime 3001 := by norm_num
private theorem prime_3011 : Nat.Prime 3011 := by norm_num
private theorem prime_3079 : Nat.Prime 3079 := by norm_num
private theorem prime_3083 : Nat.Prime 3083 := by norm_num
private theorem prime_3109 : Nat.Prime 3109 := by norm_num
private theorem prime_3137 : Nat.Prime 3137 := by norm_num
private theorem prime_3299 : Nat.Prime 3299 := by norm_num
private theorem prime_3313 : Nat.Prime 3313 := by norm_num
private theorem prime_3371 : Nat.Prime 3371 := by norm_num
private theorem prime_3457 : Nat.Prime 3457 := by norm_num
private theorem prime_3461 : Nat.Prime 3461 := by norm_num
private theorem prime_3491 : Nat.Prime 3491 := by norm_num
private theorem prime_3499 : Nat.Prime 3499 := by norm_num
private theorem prime_3517 : Nat.Prime 3517 := by norm_num
private theorem prime_3547 : Nat.Prime 3547 := by norm_num
private theorem prime_3583 : Nat.Prime 3583 := by norm_num
private theorem prime_3673 : Nat.Prime 3673 := by norm_num
private theorem prime_3677 : Nat.Prime 3677 := by norm_num
private theorem prime_3769 : Nat.Prime 3769 := by norm_num
private theorem prime_3793 : Nat.Prime 3793 := by norm_num
private theorem prime_3803 : Nat.Prime 3803 := by norm_num
private theorem prime_3853 : Nat.Prime 3853 := by norm_num
private theorem prime_3881 : Nat.Prime 3881 := by norm_num
private theorem prime_3907 : Nat.Prime 3907 := by norm_num
private theorem prime_3923 : Nat.Prime 3923 := by norm_num
private theorem prime_3943 : Nat.Prime 3943 := by norm_num
private theorem prime_3947 : Nat.Prime 3947 := by norm_num
private theorem prime_4001 : Nat.Prime 4001 := by norm_num
private theorem prime_4139 : Nat.Prime 4139 := by norm_num
private theorem prime_4337 : Nat.Prime 4337 := by norm_num
private theorem prime_4567 : Nat.Prime 4567 := by norm_num
private theorem prime_4657 : Nat.Prime 4657 := by norm_num
private theorem prime_4691 : Nat.Prime 4691 := by norm_num
private theorem prime_4793 : Nat.Prime 4793 := by norm_num
private theorem prime_4831 : Nat.Prime 4831 := by norm_num
private theorem prime_4871 : Nat.Prime 4871 := by norm_num
private theorem prime_4969 : Nat.Prime 4969 := by norm_num
private theorem prime_4987 : Nat.Prime 4987 := by norm_num
private theorem prime_4999 : Nat.Prime 4999 := by norm_num
private theorem prime_5147 : Nat.Prime 5147 := by norm_num
private theorem prime_5167 : Nat.Prime 5167 := by norm_num
private theorem prime_5231 : Nat.Prime 5231 := by norm_num
private theorem prime_5323 : Nat.Prime 5323 := by norm_num
private theorem prime_5419 : Nat.Prime 5419 := by norm_num
private theorem prime_5431 : Nat.Prime 5431 := by norm_num
private theorem prime_5581 : Nat.Prime 5581 := by norm_num
private theorem prime_5843 : Nat.Prime 5843 := by norm_num
private theorem prime_5903 : Nat.Prime 5903 := by norm_num
private theorem prime_6053 : Nat.Prime 6053 := by norm_num
private theorem prime_6221 : Nat.Prime 6221 := by norm_num
private theorem prime_6271 : Nat.Prime 6271 := by norm_num
private theorem prime_6337 : Nat.Prime 6337 := by norm_num
private theorem prime_6607 : Nat.Prime 6607 := by norm_num
private theorem prime_6679 : Nat.Prime 6679 := by norm_num
private theorem prime_6733 : Nat.Prime 6733 := by norm_num
private theorem prime_6829 : Nat.Prime 6829 := by norm_num
private theorem prime_6841 : Nat.Prime 6841 := by norm_num
private theorem prime_6959 : Nat.Prime 6959 := by norm_num
private theorem prime_7109 : Nat.Prime 7109 := by norm_num
private theorem prime_7177 : Nat.Prime 7177 := by norm_num
private theorem prime_7211 : Nat.Prime 7211 := by norm_num
private theorem prime_7393 : Nat.Prime 7393 := by norm_num
private theorem prime_7417 : Nat.Prime 7417 := by norm_num
private theorem prime_7481 : Nat.Prime 7481 := by norm_num
private theorem prime_7823 : Nat.Prime 7823 := by norm_num
private theorem prime_8017 : Nat.Prime 8017 := by norm_num
private theorem prime_8101 : Nat.Prime 8101 := by norm_num
private theorem prime_8293 : Nat.Prime 8293 := by norm_num
private theorem prime_8693 : Nat.Prime 8693 := by norm_num
private theorem prime_8867 : Nat.Prime 8867 := by norm_num
private theorem prime_9277 : Nat.Prime 9277 := by norm_num
private theorem prime_9473 : Nat.Prime 9473 := by norm_num
private theorem prime_9601 : Nat.Prime 9601 := by norm_num
private theorem prime_9623 : Nat.Prime 9623 := by norm_num
private theorem prime_9631 : Nat.Prime 9631 := by norm_num
private theorem prime_9679 : Nat.Prime 9679 := by norm_num
private theorem prime_9689 : Nat.Prime 9689 := by norm_num
private theorem prime_10151 : Nat.Prime 10151 := by
  refine primeViaLucas 10151 7 [(2, 1), (5, 2), (7, 1), (29, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_7, prime_29]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_10271 : Nat.Prime 10271 := by
  refine primeViaLucas 10271 7 [(2, 1), (5, 1), (13, 1), (79, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_13, prime_79]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_10313 : Nat.Prime 10313 := by
  refine primeViaLucas 10313 3 [(2, 3), (1289, 1)]
    (by decide +kernel) (by simp [prime_2, prime_1289]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_11093 : Nat.Prime 11093 := by
  refine primeViaLucas 11093 2 [(2, 2), (47, 1), (59, 1)]
    (by decide +kernel) (by simp [prime_2, prime_47, prime_59]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_11593 : Nat.Prime 11593 := by
  refine primeViaLucas 11593 5 [(2, 3), (3, 2), (7, 1), (23, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_7, prime_23]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_11783 : Nat.Prime 11783 := by
  refine primeViaLucas 11783 5 [(2, 1), (43, 1), (137, 1)]
    (by decide +kernel) (by simp [prime_2, prime_43, prime_137]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_11909 : Nat.Prime 11909 := by
  refine primeViaLucas 11909 2 [(2, 2), (13, 1), (229, 1)]
    (by decide +kernel) (by simp [prime_2, prime_13, prime_229]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_12107 : Nat.Prime 12107 := by
  refine primeViaLucas 12107 2 [(2, 1), (6053, 1)]
    (by decide +kernel) (by simp [prime_2, prime_6053]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_12671 : Nat.Prime 12671 := by
  refine primeViaLucas 12671 14 [(2, 1), (5, 1), (7, 1), (181, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_7, prime_181]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_12799 : Nat.Prime 12799 := by
  refine primeViaLucas 12799 13 [(2, 1), (3, 4), (79, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_79]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_13093 : Nat.Prime 13093 := by
  refine primeViaLucas 13093 6 [(2, 2), (3, 1), (1091, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_1091]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_13613 : Nat.Prime 13613 := by
  refine primeViaLucas 13613 2 [(2, 2), (41, 1), (83, 1)]
    (by decide +kernel) (by simp [prime_2, prime_41, prime_83]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_14029 : Nat.Prime 14029 := by
  refine primeViaLucas 14029 6 [(2, 2), (3, 1), (7, 1), (167, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_7, prime_167]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_14341 : Nat.Prime 14341 := by
  refine primeViaLucas 14341 2 [(2, 2), (3, 1), (5, 1), (239, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_239]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_14447 : Nat.Prime 14447 := by
  refine primeViaLucas 14447 5 [(2, 1), (31, 1), (233, 1)]
    (by decide +kernel) (by simp [prime_2, prime_31, prime_233]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_14713 : Nat.Prime 14713 := by
  refine primeViaLucas 14713 5 [(2, 3), (3, 1), (613, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_613]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_14717 : Nat.Prime 14717 := by
  refine primeViaLucas 14717 2 [(2, 2), (13, 1), (283, 1)]
    (by decide +kernel) (by simp [prime_2, prime_13, prime_283]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_14813 : Nat.Prime 14813 := by
  refine primeViaLucas 14813 2 [(2, 2), (7, 1), (23, 2)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_23]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_14869 : Nat.Prime 14869 := by
  refine primeViaLucas 14869 2 [(2, 2), (3, 2), (7, 1), (59, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_7, prime_59]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_14897 : Nat.Prime 14897 := by
  refine primeViaLucas 14897 3 [(2, 4), (7, 2), (19, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_19]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_15073 : Nat.Prime 15073 := by
  refine primeViaLucas 15073 5 [(2, 5), (3, 1), (157, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_157]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_15107 : Nat.Prime 15107 := by
  refine primeViaLucas 15107 2 [(2, 1), (7, 1), (13, 1), (83, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_13, prime_83]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_15173 : Nat.Prime 15173 := by
  refine primeViaLucas 15173 2 [(2, 2), (3793, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3793]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_15647 : Nat.Prime 15647 := by
  refine primeViaLucas 15647 5 [(2, 1), (7823, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7823]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_16691 : Nat.Prime 16691 := by
  refine primeViaLucas 16691 6 [(2, 1), (5, 1), (1669, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_1669]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_16787 : Nat.Prime 16787 := by
  refine primeViaLucas 16787 2 [(2, 1), (7, 1), (11, 1), (109, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_11, prime_109]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_17047 : Nat.Prime 17047 := by
  refine primeViaLucas 17047 3 [(2, 1), (3, 2), (947, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_947]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_17923 : Nat.Prime 17923 := by
  refine primeViaLucas 17923 2 [(2, 1), (3, 1), (29, 1), (103, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_29, prime_103]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_18269 : Nat.Prime 18269 := by
  refine primeViaLucas 18269 2 [(2, 2), (4567, 1)]
    (by decide +kernel) (by simp [prime_2, prime_4567]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_19559 : Nat.Prime 19559 := by
  refine primeViaLucas 19559 13 [(2, 1), (7, 1), (11, 1), (127, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_11, prime_127]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_19603 : Nat.Prime 19603 := by
  refine primeViaLucas 19603 2 [(2, 1), (3, 4), (11, 2)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_11]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_19949 : Nat.Prime 19949 := by
  refine primeViaLucas 19949 2 [(2, 2), (4987, 1)]
    (by decide +kernel) (by simp [prime_2, prime_4987]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_20149 : Nat.Prime 20149 := by
  refine primeViaLucas 20149 2 [(2, 2), (3, 1), (23, 1), (73, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_23, prime_73]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_20681 : Nat.Prime 20681 := by
  refine primeViaLucas 20681 3 [(2, 3), (5, 1), (11, 1), (47, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_11, prime_47]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_20753 : Nat.Prime 20753 := by
  refine primeViaLucas 20753 3 [(2, 4), (1297, 1)]
    (by decide +kernel) (by simp [prime_2, prime_1297]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_21319 : Nat.Prime 21319 := by
  refine primeViaLucas 21319 14 [(2, 1), (3, 1), (11, 1), (17, 1), (19, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_11, prime_17, prime_19]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_21577 : Nat.Prime 21577 := by
  refine primeViaLucas 21577 5 [(2, 3), (3, 1), (29, 1), (31, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_29, prime_31]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_21751 : Nat.Prime 21751 := by
  refine primeViaLucas 21751 3 [(2, 1), (3, 1), (5, 3), (29, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_29]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_21893 : Nat.Prime 21893 := by
  refine primeViaLucas 21893 2 [(2, 2), (13, 1), (421, 1)]
    (by decide +kernel) (by simp [prime_2, prime_13, prime_421]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_22073 : Nat.Prime 22073 := by
  refine primeViaLucas 22073 3 [(2, 3), (31, 1), (89, 1)]
    (by decide +kernel) (by simp [prime_2, prime_31, prime_89]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_23311 : Nat.Prime 23311 := by
  refine primeViaLucas 23311 3 [(2, 1), (3, 2), (5, 1), (7, 1), (37, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_7, prime_37]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_23567 : Nat.Prime 23567 := by
  refine primeViaLucas 23567 5 [(2, 1), (11783, 1)]
    (by decide +kernel) (by simp [prime_2, prime_11783]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_23917 : Nat.Prime 23917 := by
  refine primeViaLucas 23917 2 [(2, 2), (3, 1), (1993, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_1993]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_24281 : Nat.Prime 24281 := by
  refine primeViaLucas 24281 3 [(2, 3), (5, 1), (607, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_607]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_25097 : Nat.Prime 25097 := by
  refine primeViaLucas 25097 3 [(2, 3), (3137, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3137]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_25261 : Nat.Prime 25261 := by
  refine primeViaLucas 25261 7 [(2, 2), (3, 1), (5, 1), (421, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_421]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_25999 : Nat.Prime 25999 := by
  refine primeViaLucas 25999 7 [(2, 1), (3, 1), (7, 1), (619, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_7, prime_619]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_26267 : Nat.Prime 26267 := by
  refine primeViaLucas 26267 2 [(2, 1), (23, 1), (571, 1)]
    (by decide +kernel) (by simp [prime_2, prime_23, prime_571]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_28859 : Nat.Prime 28859 := by
  refine primeViaLucas 28859 2 [(2, 1), (47, 1), (307, 1)]
    (by decide +kernel) (by simp [prime_2, prime_47, prime_307]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_29021 : Nat.Prime 29021 := by
  refine primeViaLucas 29021 2 [(2, 2), (5, 1), (1451, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_1451]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_30347 : Nat.Prime 30347 := by
  refine primeViaLucas 30347 2 [(2, 1), (15173, 1)]
    (by decide +kernel) (by simp [prime_2, prime_15173]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_30977 : Nat.Prime 30977 := by
  refine primeViaLucas 30977 3 [(2, 8), (11, 2)]
    (by decide +kernel) (by simp [prime_2, prime_11]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_31643 : Nat.Prime 31643 := by
  refine primeViaLucas 31643 2 [(2, 1), (13, 1), (1217, 1)]
    (by decide +kernel) (by simp [prime_2, prime_13, prime_1217]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_32587 : Nat.Prime 32587 := by
  refine primeViaLucas 32587 2 [(2, 1), (3, 1), (5431, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5431]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_32783 : Nat.Prime 32783 := by
  refine primeViaLucas 32783 7 [(2, 1), (37, 1), (443, 1)]
    (by decide +kernel) (by simp [prime_2, prime_37, prime_443]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_33359 : Nat.Prime 33359 := by
  refine primeViaLucas 33359 7 [(2, 1), (13, 1), (1283, 1)]
    (by decide +kernel) (by simp [prime_2, prime_13, prime_1283]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_33493 : Nat.Prime 33493 := by
  refine primeViaLucas 33493 2 [(2, 2), (3, 1), (2791, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_2791]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_35171 : Nat.Prime 35171 := by
  refine primeViaLucas 35171 2 [(2, 1), (5, 1), (3517, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_3517]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_35831 : Nat.Prime 35831 := by
  refine primeViaLucas 35831 11 [(2, 1), (5, 1), (3583, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_3583]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_36541 : Nat.Prime 36541 := by
  refine primeViaLucas 36541 10 [(2, 2), (3, 2), (5, 1), (7, 1), (29, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_7, prime_29]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_36551 : Nat.Prime 36551 := by
  refine primeViaLucas 36551 7 [(2, 1), (5, 2), (17, 1), (43, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_17, prime_43]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_37273 : Nat.Prime 37273 := by
  refine primeViaLucas 37273 5 [(2, 3), (3, 1), (1553, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_1553]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_38651 : Nat.Prime 38651 := by
  refine primeViaLucas 38651 2 [(2, 1), (5, 2), (773, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_773]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_39119 : Nat.Prime 39119 := by
  refine primeViaLucas 39119 11 [(2, 1), (19559, 1)]
    (by decide +kernel) (by simp [prime_2, prime_19559]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_40099 : Nat.Prime 40099 := by
  refine primeViaLucas 40099 3 [(2, 1), (3, 1), (41, 1), (163, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_41, prime_163]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_40351 : Nat.Prime 40351 := by
  refine primeViaLucas 40351 3 [(2, 1), (3, 1), (5, 2), (269, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_269]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_40507 : Nat.Prime 40507 := by
  refine primeViaLucas 40507 2 [(2, 1), (3, 1), (43, 1), (157, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_43, prime_157]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_41243 : Nat.Prime 41243 := by
  refine primeViaLucas 41243 2 [(2, 1), (17, 1), (1213, 1)]
    (by decide +kernel) (by simp [prime_2, prime_17, prime_1213]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_41849 : Nat.Prime 41849 := by
  refine primeViaLucas 41849 3 [(2, 3), (5231, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5231]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_41851 : Nat.Prime 41851 := by
  refine primeViaLucas 41851 15 [(2, 1), (3, 3), (5, 2), (31, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_31]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_43951 : Nat.Prime 43951 := by
  refine primeViaLucas 43951 6 [(2, 1), (3, 1), (5, 2), (293, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_293]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_43963 : Nat.Prime 43963 := by
  refine primeViaLucas 43963 12 [(2, 1), (3, 1), (17, 1), (431, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_17, prime_431]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_45053 : Nat.Prime 45053 := by
  refine primeViaLucas 45053 2 [(2, 2), (7, 1), (1609, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_1609]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_46187 : Nat.Prime 46187 := by
  refine primeViaLucas 46187 2 [(2, 1), (7, 1), (3299, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_3299]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_49193 : Nat.Prime 49193 := by
  refine primeViaLucas 49193 3 [(2, 3), (11, 1), (13, 1), (43, 1)]
    (by decide +kernel) (by simp [prime_2, prime_11, prime_13, prime_43]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_49523 : Nat.Prime 49523 := by
  refine primeViaLucas 49523 2 [(2, 1), (11, 1), (2251, 1)]
    (by decide +kernel) (by simp [prime_2, prime_11, prime_2251]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_50821 : Nat.Prime 50821 := by
  refine primeViaLucas 50821 2 [(2, 2), (3, 1), (5, 1), (7, 1), (11, 2)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_7, prime_11]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_51137 : Nat.Prime 51137 := by
  refine primeViaLucas 51137 3 [(2, 6), (17, 1), (47, 1)]
    (by decide +kernel) (by simp [prime_2, prime_17, prime_47]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_51479 : Nat.Prime 51479 := by
  refine primeViaLucas 51479 7 [(2, 1), (7, 1), (3677, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_3677]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_53377 : Nat.Prime 53377 := by
  refine primeViaLucas 53377 5 [(2, 7), (3, 1), (139, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_139]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_55313 : Nat.Prime 55313 := by
  refine primeViaLucas 55313 3 [(2, 4), (3457, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3457]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_55673 : Nat.Prime 55673 := by
  refine primeViaLucas 55673 3 [(2, 3), (6959, 1)]
    (by decide +kernel) (by simp [prime_2, prime_6959]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_57529 : Nat.Prime 57529 := by
  refine primeViaLucas 57529 7 [(2, 3), (3, 2), (17, 1), (47, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_17, prime_47]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_57973 : Nat.Prime 57973 := by
  refine primeViaLucas 57973 5 [(2, 2), (3, 1), (4831, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_4831]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_67103 : Nat.Prime 67103 := by
  refine primeViaLucas 67103 5 [(2, 1), (7, 1), (4793, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_4793]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_69371 : Nat.Prime 69371 := by
  refine primeViaLucas 69371 2 [(2, 1), (5, 1), (7, 1), (991, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_7, prime_991]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_71663 : Nat.Prime 71663 := by
  refine primeViaLucas 71663 5 [(2, 1), (35831, 1)]
    (by decide +kernel) (by simp [prime_2, prime_35831]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_75277 : Nat.Prime 75277 := by
  refine primeViaLucas 75277 2 [(2, 2), (3, 3), (17, 1), (41, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_17, prime_41]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_76103 : Nat.Prime 76103 := by
  refine primeViaLucas 76103 5 [(2, 1), (13, 1), (2927, 1)]
    (by decide +kernel) (by simp [prime_2, prime_13, prime_2927]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_76831 : Nat.Prime 76831 := by
  refine primeViaLucas 76831 29 [(2, 1), (3, 1), (5, 1), (13, 1), (197, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_13, prime_197]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_77513 : Nat.Prime 77513 := by
  refine primeViaLucas 77513 3 [(2, 3), (9689, 1)]
    (by decide +kernel) (by simp [prime_2, prime_9689]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_79087 : Nat.Prime 79087 := by
  refine primeViaLucas 79087 3 [(2, 1), (3, 1), (7, 2), (269, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_7, prime_269]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_81677 : Nat.Prime 81677 := by
  refine primeViaLucas 81677 3 [(2, 2), (7, 1), (2917, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_2917]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_81967 : Nat.Prime 81967 := by
  refine primeViaLucas 81967 5 [(2, 1), (3, 1), (19, 1), (719, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_19, prime_719]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_85513 : Nat.Prime 85513 := by
  refine primeViaLucas 85513 5 [(2, 3), (3, 1), (7, 1), (509, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_7, prime_509]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_89909 : Nat.Prime 89909 := by
  refine primeViaLucas 89909 2 [(2, 2), (7, 1), (13, 2), (19, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_13, prime_19]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_96353 : Nat.Prime 96353 := by
  refine primeViaLucas 96353 3 [(2, 5), (3011, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3011]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_114833 : Nat.Prime 114833 := by
  refine primeViaLucas 114833 3 [(2, 4), (7177, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7177]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_118669 : Nat.Prime 118669 := by
  refine primeViaLucas 118669 2 [(2, 2), (3, 1), (11, 1), (29, 1), (31, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_11, prime_29, prime_31]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_128099 : Nat.Prime 128099 := by
  refine primeViaLucas 128099 2 [(2, 1), (19, 1), (3371, 1)]
    (by decide +kernel) (by simp [prime_2, prime_19, prime_3371]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_132439 : Nat.Prime 132439 := by
  refine primeViaLucas 132439 3 [(2, 1), (3, 1), (22073, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_22073]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_137413 : Nat.Prime 137413 := by
  refine primeViaLucas 137413 2 [(2, 2), (3, 2), (11, 1), (347, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_11, prime_347]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_139571 : Nat.Prime 139571 := by
  refine primeViaLucas 139571 2 [(2, 1), (5, 1), (17, 1), (821, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_17, prime_821]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_144569 : Nat.Prime 144569 := by
  refine primeViaLucas 144569 3 [(2, 3), (17, 1), (1063, 1)]
    (by decide +kernel) (by simp [prime_2, prime_17, prime_1063]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_147029 : Nat.Prime 147029 := by
  refine primeViaLucas 147029 2 [(2, 2), (7, 1), (59, 1), (89, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_59, prime_89]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_147089 : Nat.Prime 147089 := by
  refine primeViaLucas 147089 3 [(2, 4), (29, 1), (317, 1)]
    (by decide +kernel) (by simp [prime_2, prime_29, prime_317]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_148091 : Nat.Prime 148091 := by
  refine primeViaLucas 148091 2 [(2, 1), (5, 1), (59, 1), (251, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_59, prime_251]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_148123 : Nat.Prime 148123 := by
  refine primeViaLucas 148123 2 [(2, 1), (3, 3), (13, 1), (211, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_13, prime_211]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_150193 : Nat.Prime 150193 := by
  refine primeViaLucas 150193 5 [(2, 4), (3, 2), (7, 1), (149, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_7, prime_149]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_151241 : Nat.Prime 151241 := by
  refine primeViaLucas 151241 7 [(2, 3), (5, 1), (19, 1), (199, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_19, prime_199]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_160201 : Nat.Prime 160201 := by
  refine primeViaLucas 160201 7 [(2, 3), (3, 2), (5, 2), (89, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_89]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_169607 : Nat.Prime 169607 := by
  refine primeViaLucas 169607 5 [(2, 1), (137, 1), (619, 1)]
    (by decide +kernel) (by simp [prime_2, prime_137, prime_619]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_170767 : Nat.Prime 170767 := by
  refine primeViaLucas 170767 3 [(2, 1), (3, 2), (53, 1), (179, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_53, prime_179]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_175853 : Nat.Prime 175853 := by
  refine primeViaLucas 175853 2 [(2, 2), (43963, 1)]
    (by decide +kernel) (by simp [prime_2, prime_43963]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_185089 : Nat.Prime 185089 := by
  refine primeViaLucas 185089 19 [(2, 8), (3, 1), (241, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_241]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_198761 : Nat.Prime 198761 := by
  refine primeViaLucas 198761 3 [(2, 3), (5, 1), (4969, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_4969]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_201491 : Nat.Prime 201491 := by
  refine primeViaLucas 201491 2 [(2, 1), (5, 1), (20149, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_20149]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_211501 : Nat.Prime 211501 := by
  refine primeViaLucas 211501 2 [(2, 2), (3, 2), (5, 3), (47, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_47]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_220933 : Nat.Prime 220933 := by
  refine primeViaLucas 220933 5 [(2, 2), (3, 2), (17, 1), (19, 2)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_17, prime_19]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_245177 : Nat.Prime 245177 := by
  refine primeViaLucas 245177 3 [(2, 3), (19, 1), (1613, 1)]
    (by decide +kernel) (by simp [prime_2, prime_19, prime_1613]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_252877 : Nat.Prime 252877 := by
  refine primeViaLucas 252877 2 [(2, 2), (3, 1), (13, 1), (1621, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_13, prime_1621]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_253919 : Nat.Prime 253919 := by
  refine primeViaLucas 253919 7 [(2, 1), (7, 2), (2591, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_2591]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_274517 : Nat.Prime 274517 := by
  refine primeViaLucas 274517 2 [(2, 2), (11, 1), (17, 1), (367, 1)]
    (by decide +kernel) (by simp [prime_2, prime_11, prime_17, prime_367]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_279143 : Nat.Prime 279143 := by
  refine primeViaLucas 279143 5 [(2, 1), (139571, 1)]
    (by decide +kernel) (by simp [prime_2, prime_139571]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_287333 : Nat.Prime 287333 := by
  refine primeViaLucas 287333 2 [(2, 2), (29, 1), (2477, 1)]
    (by decide +kernel) (by simp [prime_2, prime_29, prime_2477]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_299393 : Nat.Prime 299393 := by
  refine primeViaLucas 299393 3 [(2, 7), (2339, 1)]
    (by decide +kernel) (by simp [prime_2, prime_2339]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_299941 : Nat.Prime 299941 := by
  refine primeViaLucas 299941 10 [(2, 2), (3, 1), (5, 1), (4999, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_4999]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_306847 : Nat.Prime 306847 := by
  refine primeViaLucas 306847 3 [(2, 1), (3, 2), (17047, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_17047]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_327869 : Nat.Prime 327869 := by
  refine primeViaLucas 327869 2 [(2, 2), (81967, 1)]
    (by decide +kernel) (by simp [prime_2, prime_81967]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_334793 : Nat.Prime 334793 := by
  refine primeViaLucas 334793 3 [(2, 3), (41849, 1)]
    (by decide +kernel) (by simp [prime_2, prime_41849]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_341749 : Nat.Prime 341749 := by
  refine primeViaLucas 341749 2 [(2, 2), (3, 2), (11, 1), (863, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_11, prime_863]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_346961 : Nat.Prime 346961 := by
  refine primeViaLucas 346961 6 [(2, 4), (5, 1), (4337, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_4337]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_367739 : Nat.Prime 367739 := by
  refine primeViaLucas 367739 2 [(2, 1), (7, 1), (26267, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_26267]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_382729 : Nat.Prime 382729 := by
  refine primeViaLucas 382729 11 [(2, 3), (3, 1), (37, 1), (431, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_37, prime_431]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_392389 : Nat.Prime 392389 := by
  refine primeViaLucas 392389 2 [(2, 2), (3, 1), (19, 1), (1721, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_19, prime_1721]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_393919 : Nat.Prime 393919 := by
  refine primeViaLucas 393919 3 [(2, 1), (3, 1), (7, 1), (83, 1), (113, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_7, prime_83, prime_113]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_403511 : Nat.Prime 403511 := by
  refine primeViaLucas 403511 11 [(2, 1), (5, 1), (40351, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_40351]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_408197 : Nat.Prime 408197 := by
  refine primeViaLucas 408197 2 [(2, 2), (19, 1), (41, 1), (131, 1)]
    (by decide +kernel) (by simp [prime_2, prime_19, prime_41, prime_131]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_422689 : Nat.Prime 422689 := by
  refine primeViaLucas 422689 26 [(2, 5), (3, 1), (7, 1), (17, 1), (37, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_7, prime_17, prime_37]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_423413 : Nat.Prime 423413 := by
  refine primeViaLucas 423413 2 [(2, 2), (11, 1), (9623, 1)]
    (by decide +kernel) (by simp [prime_2, prime_11, prime_9623]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_433679 : Nat.Prime 433679 := by
  refine primeViaLucas 433679 7 [(2, 1), (7, 1), (30977, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_30977]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_433967 : Nat.Prime 433967 := by
  refine primeViaLucas 433967 5 [(2, 1), (13, 1), (16691, 1)]
    (by decide +kernel) (by simp [prime_2, prime_13, prime_16691]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_434237 : Nat.Prime 434237 := by
  refine primeViaLucas 434237 2 [(2, 2), (11, 1), (71, 1), (139, 1)]
    (by decide +kernel) (by simp [prime_2, prime_11, prime_71, prime_139]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_436357 : Nat.Prime 436357 := by
  refine primeViaLucas 436357 2 [(2, 2), (3, 2), (17, 1), (23, 1), (31, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_17, prime_23, prime_31]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_450761 : Nat.Prime 450761 := by
  refine primeViaLucas 450761 3 [(2, 3), (5, 1), (59, 1), (191, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_59, prime_191]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_460987 : Nat.Prime 460987 := by
  refine primeViaLucas 460987 2 [(2, 1), (3, 1), (76831, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_76831]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_477359 : Nat.Prime 477359 := by
  refine primeViaLucas 477359 7 [(2, 1), (7, 2), (4871, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_4871]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_552059 : Nat.Prime 552059 := by
  refine primeViaLucas 552059 6 [(2, 1), (13, 1), (17, 1), (1249, 1)]
    (by decide +kernel) (by simp [prime_2, prime_13, prime_17, prime_1249]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_558287 : Nat.Prime 558287 := by
  refine primeViaLucas 558287 5 [(2, 1), (279143, 1)]
    (by decide +kernel) (by simp [prime_2, prime_279143]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_558541 : Nat.Prime 558541 := by
  refine primeViaLucas 558541 2 [(2, 2), (3, 2), (5, 1), (29, 1), (107, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_29, prime_107]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_574667 : Nat.Prime 574667 := by
  refine primeViaLucas 574667 2 [(2, 1), (287333, 1)]
    (by decide +kernel) (by simp [prime_2, prime_287333]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_598987 : Nat.Prime 598987 := by
  refine primeViaLucas 598987 2 [(2, 1), (3, 2), (107, 1), (311, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_107, prime_311]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_628561 : Nat.Prime 628561 := by
  refine primeViaLucas 628561 7 [(2, 4), (3, 4), (5, 1), (97, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_97]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_635197 : Nat.Prime 635197 := by
  refine primeViaLucas 635197 2 [(2, 2), (3, 1), (43, 1), (1231, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_43, prime_1231]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_657661 : Nat.Prime 657661 := by
  refine primeViaLucas 657661 2 [(2, 2), (3, 1), (5, 1), (97, 1), (113, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_97, prime_113]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_667801 : Nat.Prime 667801 := by
  refine primeViaLucas 667801 11 [(2, 3), (3, 2), (5, 2), (7, 1), (53, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_7, prime_53]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_672169 : Nat.Prime 672169 := by
  refine primeViaLucas 672169 17 [(2, 3), (3, 1), (7, 1), (4001, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_7, prime_4001]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_710327 : Nat.Prime 710327 := by
  refine primeViaLucas 710327 5 [(2, 1), (29, 1), (37, 1), (331, 1)]
    (by decide +kernel) (by simp [prime_2, prime_29, prime_37, prime_331]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_721783 : Nat.Prime 721783 := by
  refine primeViaLucas 721783 5 [(2, 1), (3, 2), (40099, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_40099]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_735479 : Nat.Prime 735479 := by
  refine primeViaLucas 735479 23 [(2, 1), (367739, 1)]
    (by decide +kernel) (by simp [prime_2, prime_367739]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_776201 : Nat.Prime 776201 := by
  refine primeViaLucas 776201 6 [(2, 3), (5, 2), (3881, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_3881]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_799993 : Nat.Prime 799993 := by
  refine primeViaLucas 799993 11 [(2, 3), (3, 2), (41, 1), (271, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_41, prime_271]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_965401 : Nat.Prime 965401 := by
  refine primeViaLucas 965401 31 [(2, 3), (3, 1), (5, 2), (1609, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_1609]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_977611 : Nat.Prime 977611 := by
  refine primeViaLucas 977611 2 [(2, 1), (3, 1), (5, 1), (32587, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_32587]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_1037273 : Nat.Prime 1037273 := by
  refine primeViaLucas 1037273 3 [(2, 3), (17, 1), (29, 1), (263, 1)]
    (by decide +kernel) (by simp [prime_2, prime_17, prime_29, prime_263]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_1104119 : Nat.Prime 1104119 := by
  refine primeViaLucas 1104119 7 [(2, 1), (552059, 1)]
    (by decide +kernel) (by simp [prime_2, prime_552059]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_1236229 : Nat.Prime 1236229 := by
  refine primeViaLucas 1236229 2 [(2, 2), (3, 1), (7, 1), (14717, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_7, prime_14717]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_1265393 : Nat.Prime 1265393 := by
  refine primeViaLucas 1265393 3 [(2, 4), (79087, 1)]
    (by decide +kernel) (by simp [prime_2, prime_79087]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_1266157 : Nat.Prime 1266157 := by
  refine primeViaLucas 1266157 2 [(2, 2), (3, 2), (35171, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_35171]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_1319023 : Nat.Prime 1319023 := by
  refine primeViaLucas 1319023 3 [(2, 1), (3, 2), (127, 1), (577, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_127, prime_577]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_1366997 : Nat.Prime 1366997 := by
  refine primeViaLucas 1366997 2 [(2, 2), (341749, 1)]
    (by decide +kernel) (by simp [prime_2, prime_341749]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_1415779 : Nat.Prime 1415779 := by
  refine primeViaLucas 1415779 2 [(2, 1), (3, 1), (7, 1), (13, 1), (2593, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_7, prime_13, prime_2593]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_1602011 : Nat.Prime 1602011 := by
  refine primeViaLucas 1602011 2 [(2, 1), (5, 1), (160201, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_160201]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_1610813 : Nat.Prime 1610813 := by
  refine primeViaLucas 1610813 2 [(2, 2), (7, 1), (57529, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_57529]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_1874111 : Nat.Prime 1874111 := by
  refine primeViaLucas 1874111 7 [(2, 1), (5, 1), (7, 1), (41, 1), (653, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_7, prime_41, prime_653]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_1924081 : Nat.Prime 1924081 := by
  refine primeViaLucas 1924081 21 [(2, 4), (3, 1), (5, 1), (8017, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_8017]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_1970359 : Nat.Prime 1970359 := by
  refine primeViaLucas 1970359 6 [(2, 1), (3, 1), (13, 1), (25261, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_13, prime_25261]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_2121907 : Nat.Prime 2121907 := by
  refine primeViaLucas 2121907 2 [(2, 1), (3, 1), (17, 1), (71, 1), (293, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_17, prime_71, prime_293]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_2332061 : Nat.Prime 2332061 := by
  refine primeViaLucas 2332061 3 [(2, 2), (5, 1), (17, 1), (19, 3)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_17, prime_19]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_2401159 : Nat.Prime 2401159 := by
  refine primeViaLucas 2401159 3 [(2, 1), (3, 1), (157, 1), (2549, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_157, prime_2549]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_2704567 : Nat.Prime 2704567 := by
  refine primeViaLucas 2704567 3 [(2, 1), (3, 1), (450761, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_450761]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_3069551 : Nat.Prime 3069551 := by
  refine primeViaLucas 3069551 7 [(2, 1), (5, 2), (11, 1), (5581, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_11, prime_5581]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_3258707 : Nat.Prime 3258707 := by
  refine primeViaLucas 3258707 5 [(2, 1), (11, 1), (148123, 1)]
    (by decide +kernel) (by simp [prime_2, prime_11, prime_148123]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_3439697 : Nat.Prime 3439697 := by
  refine primeViaLucas 3439697 3 [(2, 4), (13, 1), (23, 1), (719, 1)]
    (by decide +kernel) (by simp [prime_2, prime_13, prime_23, prime_719]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_3708293 : Nat.Prime 3708293 := by
  refine primeViaLucas 3708293 2 [(2, 2), (7, 1), (132439, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_132439]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_3939191 : Nat.Prime 3939191 := by
  refine primeViaLucas 3939191 7 [(2, 1), (5, 1), (393919, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_393919]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_3941183 : Nat.Prime 3941183 := by
  refine primeViaLucas 3941183 5 [(2, 1), (7, 1), (197, 1), (1429, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_197, prime_1429]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_4185703 : Nat.Prime 4185703 := by
  refine primeViaLucas 4185703 3 [(2, 1), (3, 3), (77513, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_77513]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_4629431 : Nat.Prime 4629431 := by
  refine primeViaLucas 4629431 7 [(2, 1), (5, 1), (13, 1), (149, 1), (239, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_13, prime_149, prime_239]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_4793077 : Nat.Prime 4793077 := by
  refine primeViaLucas 4793077 2 [(2, 2), (3, 2), (211, 1), (631, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_211, prime_631]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_5130547 : Nat.Prime 5130547 := by
  refine primeViaLucas 5130547 2 [(2, 1), (3, 1), (127, 1), (6733, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_127, prime_6733]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_5147059 : Nat.Prime 5147059 := by
  refine primeViaLucas 5147059 12 [(2, 1), (3, 1), (7, 3), (41, 1), (61, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_7, prime_41, prime_61]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_6320999 : Nat.Prime 6320999 := by
  refine primeViaLucas 6320999 11 [(2, 1), (23, 1), (137413, 1)]
    (by decide +kernel) (by simp [prime_2, prime_23, prime_137413]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_6546689 : Nat.Prime 6546689 := by
  refine primeViaLucas 6546689 3 [(2, 8), (107, 1), (239, 1)]
    (by decide +kernel) (by simp [prime_2, prime_107, prime_239]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_6721691 : Nat.Prime 6721691 := by
  refine primeViaLucas 6721691 2 [(2, 1), (5, 1), (672169, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_672169]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_7605853 : Nat.Prime 7605853 := by
  refine primeViaLucas 7605853 2 [(2, 2), (3, 1), (19, 1), (33359, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_19, prime_33359]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_7878383 : Nat.Prime 7878383 := by
  refine primeViaLucas 7878383 5 [(2, 1), (3939191, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3939191]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_9477233 : Nat.Prime 9477233 := by
  refine primeViaLucas 9477233 3 [(2, 4), (41, 1), (14447, 1)]
    (by decide +kernel) (by simp [prime_2, prime_41, prime_14447]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_10070189 : Nat.Prime 10070189 := by
  refine primeViaLucas 10070189 2 [(2, 2), (17, 1), (148091, 1)]
    (by decide +kernel) (by simp [prime_2, prime_17, prime_148091]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_10431647 : Nat.Prime 10431647 := by
  refine primeViaLucas 10431647 5 [(2, 1), (19, 1), (274517, 1)]
    (by decide +kernel) (by simp [prime_2, prime_19, prime_274517]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_14353931 : Nat.Prime 14353931 := by
  refine primeViaLucas 14353931 2 [(2, 1), (5, 1), (19, 1), (31, 1), (2437, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_19, prime_31, prime_2437]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_14690573 : Nat.Prime 14690573 := by
  refine primeViaLucas 14690573 2 [(2, 2), (13, 1), (19, 1), (14869, 1)]
    (by decide +kernel) (by simp [prime_2, prime_13, prime_19, prime_14869]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_17404033 : Nat.Prime 17404033 := by
  refine primeViaLucas 17404033 5 [(2, 7), (3, 1), (61, 1), (743, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_61, prime_743]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_20363957 : Nat.Prime 20363957 := by
  refine primeViaLucas 20363957 2 [(2, 2), (113, 1), (45053, 1)]
    (by decide +kernel) (by simp [prime_2, prime_113, prime_45053]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_20830417 : Nat.Prime 20830417 := by
  refine primeViaLucas 20830417 5 [(2, 4), (3, 1), (433967, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_433967]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_21807901 : Nat.Prime 21807901 := by
  refine primeViaLucas 21807901 7 [(2, 2), (3, 3), (5, 2), (41, 1), (197, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_41, prime_197]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_24742943 : Nat.Prime 24742943 := by
  refine primeViaLucas 24742943 5 [(2, 1), (7, 2), (61, 1), (4139, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_61, prime_4139]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_24786109 : Nat.Prime 24786109 := by
  refine primeViaLucas 24786109 6 [(2, 2), (3, 3), (19, 1), (47, 1), (257, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_19, prime_47, prime_257]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_25734881 : Nat.Prime 25734881 := by
  refine primeViaLucas 25734881 3 [(2, 5), (5, 1), (41, 1), (3923, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_41, prime_3923]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_30423413 : Nat.Prime 30423413 := by
  refine primeViaLucas 30423413 2 [(2, 2), (7605853, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7605853]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_36719927 : Nat.Prime 36719927 := by
  refine primeViaLucas 36719927 5 [(2, 1), (61, 1), (491, 1), (613, 1)]
    (by decide +kernel) (by simp [prime_2, prime_61, prime_491, prime_613]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_38161933 : Nat.Prime 38161933 := by
  refine primeViaLucas 38161933 2 [(2, 2), (3, 1), (47, 1), (71, 1), (953, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_47, prime_71, prime_953]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_39959987 : Nat.Prime 39959987 := by
  refine primeViaLucas 39959987 2 [(2, 1), (11, 1), (43, 1), (53, 1), (797, 1)]
    (by decide +kernel) (by simp [prime_2, prime_11, prime_43, prime_53, prime_797]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_42449117 : Nat.Prime 42449117 := by
  refine primeViaLucas 42449117 2 [(2, 2), (19, 1), (558541, 1)]
    (by decide +kernel) (by simp [prime_2, prime_19, prime_558541]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_50337239 : Nat.Prime 50337239 := by
  refine primeViaLucas 50337239 14 [(2, 1), (7, 1), (17, 1), (211501, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_17, prime_211501]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_55900357 : Nat.Prime 55900357 := by
  refine primeViaLucas 55900357 2 [(2, 2), (3, 1), (19, 1), (245177, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_19, prime_245177]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_64737511 : Nat.Prime 64737511 := by
  refine primeViaLucas 64737511 3 [(2, 1), (3, 1), (5, 1), (83, 1), (25999, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_83, prime_25999]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_65921353 : Nat.Prime 65921353 := by
  refine primeViaLucas 65921353 5 [(2, 3), (3, 1), (7, 1), (392389, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_7, prime_392389]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_69409819 : Nat.Prime 69409819 := by
  refine primeViaLucas 69409819 3 [(2, 1), (3, 3), (29, 1), (127, 1), (349, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_29, prime_127, prime_349]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_74210281 : Nat.Prime 74210281 := by
  refine primeViaLucas 74210281 13 [(2, 3), (3, 1), (5, 1), (31, 1), (19949, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_31, prime_19949]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_84672307 : Nat.Prime 84672307 := by
  refine primeViaLucas 84672307 2 [(2, 1), (3, 2), (163, 1), (28859, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_163, prime_28859]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_85956691 : Nat.Prime 85956691 := by
  refine primeViaLucas 85956691 2 [(2, 1), (3, 1), (5, 1), (383, 1), (7481, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_383, prime_7481]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_130519847 : Nat.Prime 130519847 := by
  refine primeViaLucas 130519847 5 [(2, 1), (17, 1), (47, 1), (81677, 1)]
    (by decide +kernel) (by simp [prime_2, prime_17, prime_47, prime_81677]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_159216157 : Nat.Prime 159216157 := by
  refine primeViaLucas 159216157 19 [(2, 2), (3, 2), (11, 2), (36551, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_11, prime_36551]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_338757781 : Nat.Prime 338757781 := by
  refine primeViaLucas 338757781 2 [(2, 2), (3, 1), (5, 1), (379, 1), (14897, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_379, prime_14897]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_374273689 : Nat.Prime 374273689 := by
  refine primeViaLucas 374273689 7 [(2, 3), (3, 1), (269, 1), (57973, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_269, prime_57973]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_381025691 : Nat.Prime 381025691 := by
  refine primeViaLucas 381025691 2 [(2, 1), (5, 1), (73, 1), (79, 1), (6607, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_73, prime_79, prime_6607]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_418258559 : Nat.Prime 418258559 := by
  refine primeViaLucas 418258559 11 [(2, 1), (827, 1), (252877, 1)]
    (by decide +kernel) (by simp [prime_2, prime_827, prime_252877]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_484454987 : Nat.Prime 484454987 := by
  refine primeViaLucas 484454987 2 [(2, 1), (37, 1), (6546689, 1)]
    (by decide +kernel) (by simp [prime_2, prime_37, prime_6546689]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_642045737 : Nat.Prime 642045737 := by
  refine primeViaLucas 642045737 3 [(2, 3), (23, 1), (191, 1), (18269, 1)]
    (by decide +kernel) (by simp [prime_2, prime_23, prime_191, prime_18269]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_726524137 : Nat.Prime 726524137 := by
  refine primeViaLucas 726524137 5 [(2, 3), (3, 2), (13, 1), (776201, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_13, prime_776201]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_905791969 : Nat.Prime 905791969 := by
  refine primeViaLucas 905791969 14 [(2, 5), (3, 2), (37, 1), (167, 1), (509, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_37, prime_167, prime_509]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_932820137 : Nat.Prime 932820137 := by
  refine primeViaLucas 932820137 3 [(2, 3), (9631, 1), (12107, 1)]
    (by decide +kernel) (by simp [prime_2, prime_9631, prime_12107]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_1014196517 : Nat.Prime 1014196517 := by
  refine primeViaLucas 1014196517 3 [(2, 2), (19, 1), (907, 1), (14713, 1)]
    (by decide +kernel) (by simp [prime_2, prime_19, prime_907, prime_14713]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_1210977611 : Nat.Prime 1210977611 := by
  refine primeViaLucas 1210977611 7 [(2, 1), (5, 1), (43, 1), (89, 1), (31643, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_43, prime_89, prime_31643]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_1435393103 : Nat.Prime 1435393103 := by
  refine primeViaLucas 1435393103 5 [(2, 1), (11, 1), (13, 1), (541, 1), (9277, 1)]
    (by decide +kernel) (by simp [prime_2, prime_11, prime_13, prime_541, prime_9277]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_1806091993 : Nat.Prime 1806091993 := by
  refine primeViaLucas 1806091993 5 [(2, 3), (3, 4), (31, 1), (89909, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_31, prime_89909]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_3852274423 : Nat.Prime 3852274423 := by
  refine primeViaLucas 3852274423 37 [(2, 1), (3, 1), (642045737, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_642045737]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_4689387793 : Nat.Prime 4689387793 := by
  refine primeViaLucas 4689387793 7 [(2, 4), (3, 2), (41, 1), (227, 1), (3499, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_41, prime_227, prime_3499]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_7462748233 : Nat.Prime 7462748233 := by
  refine primeViaLucas 7462748233 5 [(2, 3), (3, 2), (239, 1), (433679, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_239, prime_433679]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_9367508141 : Nat.Prime 9367508141 := by
  refine primeViaLucas 9367508141 2 [(2, 2), (5, 1), (1399, 1), (334793, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_1399, prime_334793]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_21732264427 : Nat.Prime 21732264427 := by
  refine primeViaLucas 21732264427 3 [(2, 1), (3, 1), (23, 1), (37, 3), (3109, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_23, prime_37, prime_3109]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_33269991281 : Nat.Prime 33269991281 := by
  refine primeViaLucas 33269991281 6 [(2, 4), (5, 1), (23, 1), (1427, 1), (12671, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_23, prime_1427, prime_12671]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_50755370891 : Nat.Prime 50755370891 := by
  refine primeViaLucas 50755370891 2 [(2, 1), (5, 1), (7, 1), (19, 1), (38161933, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_7, prime_19, prime_38161933]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_159439184963 : Nat.Prime 159439184963 := by
  refine primeViaLucas 159439184963 2 [(2, 1), (17, 1), (4689387793, 1)]
    (by decide +kernel) (by simp [prime_2, prime_17, prime_4689387793]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_355508889271 : Nat.Prime 355508889271 := by
  refine primeViaLucas 355508889271 7 [(2, 1), (3, 1), (5, 1), (14813, 1), (799993, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_14813, prime_799993]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_652352770217 : Nat.Prime 652352770217 := by
  refine primeViaLucas 652352770217 5 [(2, 3), (7, 1), (41, 1), (5323, 1), (53377, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_41, prime_5323, prime_53377]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_772211439841 : Nat.Prime 772211439841 := by
  refine primeViaLucas 772211439841 23 [(2, 5), (3, 1), (5, 1), (19, 1), (84672307, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_19, prime_84672307]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_1160260170551 : Nat.Prime 1160260170551 := by
  refine primeViaLucas 1160260170551 11 [(2, 1), (5, 2), (13, 1), (41, 1), (103, 1), (422689, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_13, prime_41, prime_103, prime_422689]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_2011514590879 : Nat.Prime 2011514590879 := by
  refine primeViaLucas 2011514590879 3 [(2, 1), (3, 1), (13, 1), (59, 1), (67, 1), (199, 1), (32783, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_13, prime_59, prime_67, prime_199, prime_32783]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_2065196793281 : Nat.Prime 2065196793281 := by
  refine primeViaLucas 2065196793281 11 [(2, 6), (5, 1), (1021, 1), (6320999, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_1021, prime_6320999]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_2627130288637 : Nat.Prime 2627130288637 := by
  refine primeViaLucas 2627130288637 2 [(2, 2), (3, 2), (7, 1), (53, 1), (8101, 1), (24281, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_7, prime_53, prime_8101, prime_24281]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_4783175548891 : Nat.Prime 4783175548891 := by
  refine primeViaLucas 4783175548891 3 [(2, 1), (3, 1), (5, 1), (159439184963, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5, prime_159439184963]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_8046058363517 : Nat.Prime 8046058363517 := by
  refine primeViaLucas 8046058363517 2 [(2, 2), (2011514590879, 1)]
    (by decide +kernel) (by simp [prime_2, prime_2011514590879]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_142076569757887 : Nat.Prime 142076569757887 := by
  refine primeViaLucas 142076569757887 5 [(2, 1), (3, 7), (51137, 1), (635197, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_51137, prime_635197]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_451722800929901 : Nat.Prime 451722800929901 := by
  refine primeViaLucas 451722800929901 2 [(2, 2), (5, 2), (89, 1), (50755370891, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_89, prime_50755370891]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_3353501763110549 : Nat.Prime 3353501763110549 := by
  refine primeViaLucas 3353501763110549 2 [(2, 2), (7, 2), (19, 1), (2153, 1), (418258559, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_19, prime_2153, prime_418258559]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)
private theorem prime_6707003526221099 : Nat.Prime 6707003526221099 := by
  refine primeViaLucas 6707003526221099 2 [(2, 1), (3353501763110549, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3353501763110549]) ?_ ?_
  · reduce_mod_char
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' constructor
    all_goals (reduce_mod_char; decide +kernel)

/- Trajectories are checked backwards, sharing any common tails. -/
private theorem stops_26565366199886547909 : ReachesStop 26565366199886547909 :=
  certifiedStop 26565366199886547909 [(3, 1), (19603, 1), (451722800929901, 1)]
    (by decide +kernel) (by simp [prime_3, prime_19603, prime_451722800929901])
    (by decide +kernel)
private theorem stops_7786831093942695939 : ReachesStop 7786831093942695939 :=
  certifiedStop 7786831093942695939 [(3, 3), (43, 1), (6707003526221099, 1)]
    (by decide +kernel) (by simp [prime_3, prime_43, prime_6707003526221099])
    (by decide +kernel)
private theorem stops_2390882957989789311 : ReachesStop 2390882957989789311 :=
  certifiedStep 2390882957989789311 26565366199886547909 [(3, 3), (83, 1), (3001, 1), (355508889271, 1)]
    (by decide +kernel) (by simp [prime_3, prime_83, prime_3001, prime_355508889271])
    (by decide +kernel) stops_26565366199886547909
private theorem stops_731515896961379309 : ReachesStop 731515896961379309 :=
  certifiedStep 731515896961379309 7786831093942695939 [(13, 1), (251, 1), (598987, 1), (374273689, 1)]
    (by decide +kernel) (by simp [prime_13, prime_251, prime_598987, prime_374273689])
    (by decide +kernel) stops_7786831093942695939
private theorem stops_211026959559645329 : ReachesStop 211026959559645329 :=
  certifiedStep 211026959559645329 2390882957989789311 [(239, 1), (761, 1), (1160260170551, 1)]
    (by decide +kernel) (by simp [prime_239, prime_761, prime_1160260170551])
    (by decide +kernel) stops_2390882957989789311
private theorem stops_65836430726524137 : ReachesStop 65836430726524137 :=
  certifiedStep 65836430726524137 731515896961379309 [(3, 2), (9473, 1), (772211439841, 1)]
    (by decide +kernel) (by simp [prime_3, prime_9473, prime_772211439841])
    (by decide +kernel) stops_731515896961379309
private theorem stops_5688467085164419 : ReachesStop 5688467085164419 :=
  certifiedStep 5688467085164419 211026959559645329 [(211, 1), (1236229, 1), (21807901, 1)]
    (by decide +kernel) (by simp [prime_211, prime_1236229, prime_21807901])
    (by decide +kernel) stops_211026959559645329
private theorem stops_4783175548891091 : ReachesStop 4783175548891091 :=
  certifiedStep 4783175548891091 65836430726524137 [(11, 1), (83, 1), (7211, 1), (726524137, 1)]
    (by decide +kernel) (by simp [prime_11, prime_83, prime_7211, prime_726524137])
    (by decide +kernel) stops_65836430726524137
private theorem stops_4642575675749309 : ReachesStop 4642575675749309 :=
  certifiedStop 4642575675749309 [(577, 1), (8046058363517, 1)]
    (by decide +kernel) (by simp [prime_577, prime_8046058363517])
    (by decide +kernel)
private theorem stops_484454987055673 : ReachesStop 484454987055673 :=
  certifiedStep 484454987055673 5688467085164419 [(19, 1), (3947, 1), (21577, 1), (299393, 1)]
    (by decide +kernel) (by simp [prime_19, prime_3947, prime_21577, prime_299393])
    (by decide +kernel) stops_5688467085164419
private theorem stops_435268974949081 : ReachesStop 435268974949081 :=
  certifiedStep 435268974949081 4783175548891091 [(7, 1), (13, 1), (4783175548891, 1)]
    (by decide +kernel) (by simp [prime_7, prime_13, prime_4783175548891])
    (by decide +kernel) stops_4783175548891091
private theorem stops_426229709273661 : ReachesStop 426229709273661 :=
  certifiedStop 426229709273661 [(3, 1), (142076569757887, 1)]
    (by decide +kernel) (by simp [prime_3, prime_142076569757887])
    (by decide +kernel)
private theorem stops_417831810817437 : ReachesStop 417831810817437 :=
  certifiedStep 417831810817437 4642575675749309 [(3, 2), (6221, 1), (7462748233, 1)]
    (by decide +kernel) (by simp [prime_3, prime_6221, prime_7462748233])
    (by decide +kernel) stops_4642575675749309
private theorem stops_130211312763181 : ReachesStop 130211312763181 :=
  certifiedStop 130211312763181 [(13, 1), (193, 1), (1031, 1), (50337239, 1)]
    (by decide +kernel) (by simp [prime_13, prime_193, prime_1031, prime_50337239])
    (by decide +kernel)
private theorem stops_45316257709531 : ReachesStop 45316257709531 :=
  certifiedStop 45316257709531 [(197, 1), (5419, 1), (42449117, 1)]
    (by decide +kernel) (by simp [prime_197, prime_5419, prime_42449117])
    (by decide +kernel)
private theorem stops_44661214906829 : ReachesStop 44661214906829 :=
  certifiedStop 44661214906829 [(17, 1), (2627130288637, 1)]
    (by decide +kernel) (by simp [prime_17, prime_2627130288637])
    (by decide +kernel)
private theorem stops_39527097459317 : ReachesStop 39527097459317 :=
  certifiedStep 39527097459317 426229709273661 [(13, 1), (211, 1), (43951, 1), (327869, 1)]
    (by decide +kernel) (by simp [prime_13, prime_211, prime_43951, prime_327869])
    (by decide +kernel) stops_426229709273661
private theorem stops_35256786970869 : ReachesStop 35256786970869 :=
  certifiedStep 35256786970869 435268974949081 [(3, 4), (6271, 1), (69409819, 1)]
    (by decide +kernel) (by simp [prime_3, prime_6271, prime_69409819])
    (by decide +kernel) stops_435268974949081
private theorem stops_34155118127097 : ReachesStop 34155118127097 :=
  certifiedStep 34155118127097 417831810817437 [(3, 2), (11, 1), (19, 1), (14341, 1), (1266157, 1)]
    (by decide +kernel) (by simp [prime_3, prime_11, prime_19, prime_14341, prime_1266157])
    (by decide +kernel) stops_417831810817437
private theorem stops_33269991281067 : ReachesStop 33269991281067 :=
  certifiedStop 33269991281067 [(3, 1), (17, 1), (652352770217, 1)]
    (by decide +kernel) (by simp [prime_3, prime_17, prime_652352770217])
    (by decide +kernel)
private theorem stops_26971062491251 : ReachesStop 26971062491251 :=
  certifiedStep 26971062491251 484454987055673 [(55673, 1), (484454987, 1)]
    (by decide +kernel) (by simp [prime_55673, prime_484454987])
    (by decide +kernel) stops_484454987055673
private theorem stops_6937107448433 : ReachesStop 6937107448433 :=
  certifiedStop 6937107448433 [(3461, 1), (15647, 1), (128099, 1)]
    (by decide +kernel) (by simp [prime_3461, prime_15647, prime_128099])
    (by decide +kernel)
private theorem stops_4319092521387 : ReachesStop 4319092521387 :=
  certifiedStep 4319092521387 45316257709531 [(3, 3), (7, 1), (353, 1), (64737511, 1)]
    (by decide +kernel) (by simp [prime_3, prime_7, prime_353, prime_64737511])
    (by decide +kernel) stops_45316257709531
private theorem stops_3852274423059 : ReachesStop 3852274423059 :=
  certifiedStep 3852274423059 39527097459317 [(3, 2), (17, 1), (29, 2), (47, 1), (439, 1), (1451, 1)]
    (by decide +kernel) (by simp [prime_3, prime_17, prime_29, prime_47, prime_439, prime_1451])
    (by decide +kernel) stops_39527097459317
private theorem stops_3515799096353 : ReachesStop 3515799096353 :=
  certifiedStop 3515799096353 [(3769, 1), (932820137, 1)]
    (by decide +kernel) (by simp [prime_3769, prime_932820137])
    (by decide +kernel)
private theorem stops_3313046458319 : ReachesStop 3313046458319 :=
  certifiedStep 3313046458319 34155118127097 [(13, 1), (47, 1), (97, 1), (55900357, 1)]
    (by decide +kernel) (by simp [prime_13, prime_47, prime_97, prime_55900357])
    (by decide +kernel) stops_34155118127097
private theorem stops_3063814787693 : ReachesStop 3063814787693 :=
  certifiedStep 3063814787693 35256786970869 [(11, 1), (79, 1), (137, 1), (25734881, 1)]
    (by decide +kernel) (by simp [prime_11, prime_79, prime_137, prime_25734881])
    (by decide +kernel) stops_35256786970869
private theorem stops_3049914365521 : ReachesStop 3049914365521 :=
  certifiedStep 3049914365521 44661214906829 [(1489, 1), (6829, 1), (299941, 1)]
    (by decide +kernel) (by simp [prime_1489, prime_6829, prime_299941])
    (by decide +kernel) stops_44661214906829
private theorem stops_2747065921353 : ReachesStop 2747065921353 :=
  certifiedStep 2747065921353 130211312763181 [(3, 2), (13, 2), (1806091993, 1)]
    (by decide +kernel) (by simp [prime_3, prime_13, prime_1806091993])
    (by decide +kernel) stops_130211312763181
private theorem stops_2229089415827 : ReachesStop 2229089415827 :=
  certifiedStep 2229089415827 33269991281067 [(67, 1), (33269991281, 1)]
    (by decide +kernel) (by simp [prime_67, prime_33269991281])
    (by decide +kernel) stops_33269991281067
private theorem stops_2065196793281 : ReachesStop 2065196793281 :=
  certifiedStop 2065196793281 [(2065196793281, 1)]
    (by decide +kernel) (by simp [prime_2065196793281])
    (by decide +kernel)
private theorem stops_1685451530721 : ReachesStop 1685451530721 :=
  certifiedStep 1685451530721 26971062491251 [(3, 1), (7, 1), (3853, 1), (20830417, 1)]
    (by decide +kernel) (by simp [prime_3, prime_7, prime_3853, prime_20830417])
    (by decide +kernel) stops_26971062491251
private theorem stops_1265393034541 : ReachesStop 1265393034541 :=
  certifiedStop 1265393034541 [(657661, 1), (1924081, 1)]
    (by decide +kernel) (by simp [prime_657661, prime_1924081])
    (by decide +kernel)
private theorem stops_516705245643 : ReachesStop 516705245643 :=
  certifiedStep 516705245643 6937107448433 [(3, 1), (37, 1), (67103, 1), (69371, 1)]
    (by decide +kernel) (by simp [prime_3, prime_37, prime_67103, prime_69371])
    (by decide +kernel) stops_6937107448433
private theorem stops_511074228829 : ReachesStop 511074228829 :=
  certifiedStop 511074228829 [(25097, 1), (20363957, 1)]
    (by decide +kernel) (by simp [prime_25097, prime_20363957])
    (by decide +kernel)
private theorem stops_399599870453 : ReachesStop 399599870453 :=
  certifiedStep 399599870453 4319092521387 [(7, 2), (23, 1), (617, 1), (574667, 1)]
    (by decide +kernel) (by simp [prime_7, prime_23, prime_617, prime_574667])
    (by decide +kernel) stops_4319092521387
private theorem stops_338757781047 : ReachesStop 338757781047 :=
  certifiedStep 338757781047 3515799096353 [(3, 1), (7, 2), (23917, 1), (96353, 1)]
    (by decide +kernel) (by simp [prime_3, prime_7, prime_23917, prime_96353])
    (by decide +kernel) stops_3515799096353
private theorem stops_309127768653 : ReachesStop 309127768653 :=
  certifiedStop 309127768653 [(3, 1), (11, 1), (9367508141, 1)]
    (by decide +kernel) (by simp [prime_3, prime_11, prime_9367508141])
    (by decide +kernel)
private theorem stops_227284190957 : ReachesStop 227284190957 :=
  certifiedStep 227284190957 3852274423059 [(59, 1), (3852274423, 1)]
    (by decide +kernel) (by simp [prime_59, prime_3852274423])
    (by decide +kernel) stops_3852274423059
private theorem stops_199307878383 : ReachesStop 199307878383 :=
  certifiedStep 199307878383 2229089415827 [(3, 1), (743, 1), (2447, 1), (36541, 1)]
    (by decide +kernel) (by simp [prime_3, prime_743, prime_2447, prime_36541])
    (by decide +kernel) stops_2229089415827
private theorem stops_191444363079 : ReachesStop 191444363079 :=
  certifiedStep 191444363079 3063814787693 [(3, 1), (6337, 1), (10070189, 1)]
    (by decide +kernel) (by simp [prime_3, prime_6337, prime_10070189])
    (by decide +kernel) stops_3063814787693
private theorem stops_181085956691 : ReachesStop 181085956691 :=
  certifiedStep 181085956691 2747065921353 [(41, 1), (67, 1), (65921353, 1)]
    (by decide +kernel) (by simp [prime_41, prime_67, prime_65921353])
    (by decide +kernel) stops_2747065921353
private theorem stops_153916410847 : ReachesStop 153916410847 :=
  certifiedStep 153916410847 3313046458319 [(29, 1), (3313, 1), (1602011, 1)]
    (by decide +kernel) (by simp [prime_29, prime_3313, prime_1602011])
    (by decide +kernel) stops_3313046458319
private theorem stops_149743096563 : ReachesStop 149743096563 :=
  certifiedStep 149743096563 3049914365521 [(3, 1), (131, 1), (381025691, 1)]
    (by decide +kernel) (by simp [prime_3, prime_131, prime_381025691])
    (by decide +kernel) stops_3049914365521
private theorem stops_130393586562 : ReachesStop 130393586562 :=
  certifiedStep 130393586562 2065196793281 [(2, 1), (3, 1), (21732264427, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_21732264427])
    (by decide +kernel) stops_2065196793281
private theorem stops_121521055313 : ReachesStop 121521055313 :=
  certifiedStep 121521055313 1685451530721 [(7, 3), (103, 1), (3439697, 1)]
    (by decide +kernel) (by simp [prime_7, prime_103, prime_3439697])
    (by decide +kernel) stops_1685451530721
private theorem stops_43707939613 : ReachesStop 43707939613 :=
  certifiedStep 43707939613 1265393034541 [(13, 1), (2657, 1), (1265393, 1)]
    (by decide +kernel) (by simp [prime_13, prime_2657, prime_1265393])
    (by decide +kernel) stops_1265393034541
private theorem stops_37930931619 : ReachesStop 37930931619 :=
  certifiedStep 37930931619 511074228829 [(3, 1), (7, 1), (73, 1), (24742943, 1)]
    (by decide +kernel) (by simp [prime_3, prime_7, prime_73, prime_24742943])
    (by decide +kernel) stops_511074228829
private theorem stops_27383305959 : ReachesStop 27383305959 :=
  certifiedStep 27383305959 309127768653 [(3, 3), (1014196517, 1)]
    (by decide +kernel) (by simp [prime_3, prime_1014196517])
    (by decide +kernel) stops_309127768653
private theorem stops_27104237381 : ReachesStop 27104237381 :=
  certifiedStep 27104237381 516705245643 [(13, 1), (5167, 1), (403511, 1)]
    (by decide +kernel) (by simp [prime_13, prime_5167, prime_403511])
    (by decide +kernel) stops_516705245643
private theorem stops_23910735479 : ReachesStop 23910735479 :=
  certifiedStop 23910735479 [(118669, 1), (201491, 1)]
    (by decide +kernel) (by simp [prime_118669, prime_201491])
    (by decide +kernel)
private theorem stops_21751096983 : ReachesStop 21751096983 :=
  certifiedStep 21751096983 227284190957 [(3, 1), (7, 1), (11, 1), (29, 1), (157, 1), (20681, 1)]
    (by decide +kernel) (by simp [prime_3, prime_7, prime_11, prime_29, prime_157, prime_20681])
    (by decide +kernel) stops_227284190957
private theorem stops_18101874111 : ReachesStop 18101874111 :=
  certifiedStep 18101874111 399599870453 [(3, 1), (151, 1), (39959987, 1)]
    (by decide +kernel) (by simp [prime_3, prime_151, prime_39959987])
    (by decide +kernel) stops_399599870453
private theorem stops_15921615707 : ReachesStop 15921615707 :=
  certifiedStep 15921615707 338757781047 [(47, 1), (338757781, 1)]
    (by decide +kernel) (by simp [prime_47, prime_338757781])
    (by decide +kernel) stops_338757781047
private theorem stops_15701617319 : ReachesStop 15701617319 :=
  certifiedStep 15701617319 199307878383 [(1993, 1), (7878383, 1)]
    (by decide +kernel) (by simp [prime_1993, prime_7878383])
    (by decide +kernel) stops_199307878383
private theorem stops_15558161071 : ReachesStop 15558161071 :=
  certifiedStep 15558161071 181085956691 [(181, 1), (85956691, 1)]
    (by decide +kernel) (by simp [prime_181, prime_85956691])
    (by decide +kernel) stops_181085956691
private theorem stops_15124104677 : ReachesStop 15124104677 :=
  certifiedStep 15124104677 191444363079 [(11, 1), (79, 1), (17404033, 1)]
    (by decide +kernel) (by simp [prime_11, prime_79, prime_17404033])
    (by decide +kernel) stops_191444363079
private theorem stops_14459633309 : ReachesStop 14459633309 :=
  certifiedStep 14459633309 149743096563 [(11, 1), (61, 1), (1583, 1), (13613, 1)]
    (by decide +kernel) (by simp [prime_11, prime_61, prime_1583, prime_13613])
    (by decide +kernel) stops_149743096563
private theorem stops_13036719927 : ReachesStop 13036719927 :=
  certifiedStep 13036719927 153916410847 [(3, 1), (7, 1), (11, 2), (5130547, 1)]
    (by decide +kernel) (by simp [prime_3, prime_7, prime_11, prime_5130547])
    (by decide +kernel) stops_153916410847
private theorem stops_6721691073 : ReachesStop 6721691073 :=
  certifiedStep 6721691073 121521055313 [(3, 1), (40507, 1), (55313, 1)]
    (by decide +kernel) (by simp [prime_3, prime_40507, prime_55313])
    (by decide +kernel) stops_121521055313
private theorem stops_5116625306 : ReachesStop 5116625306 :=
  certifiedStep 5116625306 130393586562 [(2, 1), (13, 1), (139, 1), (1415779, 1)]
    (by decide +kernel) (by simp [prime_2, prime_13, prime_139, prime_1415779])
    (by decide +kernel) stops_130393586562
private theorem stops_4185108867 : ReachesStop 4185108867 :=
  certifiedStop 4185108867 [(3, 1), (2089, 1), (667801, 1)]
    (by decide +kernel) (by simp [prime_3, prime_2089, prime_667801])
    (by decide +kernel)
private theorem stops_3533630867 : ReachesStop 3533630867 :=
  certifiedStep 3533630867 37930931619 [(13, 1), (3793, 1), (71663, 1)]
    (by decide +kernel) (by simp [prime_13, prime_3793, prime_71663])
    (by decide +kernel) stops_37930931619
private theorem stops_3469610881 : ReachesStop 3469610881 :=
  certifiedStep 3469610881 43707939613 [(11, 1), (19, 1), (23, 1), (721783, 1)]
    (by decide +kernel) (by simp [prime_11, prime_19, prime_23, prime_721783])
    (by decide +kernel) stops_43707939613
private theorem stops_2717375907 : ReachesStop 2717375907 :=
  certifiedStop 2717375907 [(3, 1), (905791969, 1)]
    (by decide +kernel) (by simp [prime_3, prime_905791969])
    (by decide +kernel)
private theorem stops_2479877093 : ReachesStop 2479877093 :=
  certifiedStop 2479877093 [(19, 1), (130519847, 1)]
    (by decide +kernel) (by simp [prime_19, prime_130519847])
    (by decide +kernel)
private theorem stops_2109477233 : ReachesStop 2109477233 :=
  certifiedStep 2109477233 21751096983 [(293, 1), (331, 1), (21751, 1)]
    (by decide +kernel) (by simp [prime_293, prime_331, prime_21751])
    (by decide +kernel) stops_21751096983
private theorem stops_1758530289 : ReachesStop 1758530289 :=
  certifiedStep 1758530289 23910735479 [(3, 1), (797, 1), (735479, 1)]
    (by decide +kernel) (by simp [prime_3, prime_797, prime_735479])
    (by decide +kernel) stops_23910735479
private theorem stops_1631770847 : ReachesStop 1631770847 :=
  certifiedStep 1631770847 27383305959 [(7, 1), (59, 1), (101, 1), (39119, 1)]
    (by decide +kernel) (by simp [prime_7, prime_59, prime_101, prime_39119])
    (by decide +kernel) stops_27383305959
private theorem stops_1435393103 : ReachesStop 1435393103 :=
  certifiedStop 1435393103 [(1435393103, 1)]
    (by decide +kernel) (by simp [prime_1435393103])
    (by decide +kernel)
private theorem stops_1301366997 : ReachesStop 1301366997 :=
  certifiedStep 1301366997 14459633309 [(3, 2), (7, 1), (37, 1), (558287, 1)]
    (by decide +kernel) (by simp [prime_3, prime_7, prime_37, prime_558287])
    (by decide +kernel) stops_14459633309
private theorem stops_1210977611 : ReachesStop 1210977611 :=
  certifiedStop 1210977611 [(1210977611, 1)]
    (by decide +kernel) (by simp [prime_1210977611])
    (by decide +kernel)
private theorem stops_1196913103 : ReachesStop 1196913103 :=
  certifiedStop 1196913103 [(29021, 1), (41243, 1)]
    (by decide +kernel) (by simp [prime_29021, prime_41243])
    (by decide +kernel)
private theorem stops_1160555267 : ReachesStop 1160555267 :=
  certifiedStop 1160555267 [(79, 1), (14690573, 1)]
    (by decide +kernel) (by simp [prime_79, prime_14690573])
    (by decide +kernel)
private theorem stops_1148330251 : ReachesStop 1148330251 :=
  certifiedStep 1148330251 27104237381 [(271, 1), (1433, 1), (2957, 1)]
    (by decide +kernel) (by simp [prime_271, prime_1433, prime_2957])
    (by decide +kernel) stops_27104237381
private theorem stops_1137049523 : ReachesStop 1137049523 :=
  certifiedStop 1137049523 [(109, 1), (10431647, 1)]
    (by decide +kernel) (by simp [prime_109, prime_10431647])
    (by decide +kernel)
private theorem stops_1114513099 : ReachesStop 1114513099 :=
  certifiedStep 1114513099 15921615707 [(7, 1), (159216157, 1)]
    (by decide +kernel) (by simp [prime_7, prime_159216157])
    (by decide +kernel) stops_15921615707
private theorem stops_1104629431 : ReachesStop 1104629431 :=
  certifiedStep 1104629431 15558161071 [(71, 1), (1109, 1), (14029, 1)]
    (by decide +kernel) (by simp [prime_71, prime_1109, prime_14029])
    (by decide +kernel) stops_15558161071
private theorem stops_707354157 : ReachesStop 707354157 :=
  certifiedStep 707354157 15124104677 [(3, 1), (1559, 1), (151241, 1)]
    (by decide +kernel) (by simp [prime_3, prime_1559, prime_151241])
    (by decide +kernel) stops_15124104677
private theorem stops_490683443 : ReachesStop 490683443 :=
  certifiedStep 490683443 6721691073 [(73, 1), (6721691, 1)]
    (by decide +kernel) (by simp [prime_73, prime_6721691])
    (by decide +kernel) stops_6721691073
private theorem stops_477359051 : ReachesStop 477359051 :=
  certifiedStep 477359051 13036719927 [(13, 1), (36719927, 1)]
    (by decide +kernel) (by simp [prime_13, prime_36719927])
    (by decide +kernel) stops_13036719927
private theorem stops_394118309 : ReachesStop 394118309 :=
  certifiedStop 394118309 [(13, 2), (2332061, 1)]
    (by decide +kernel) (by simp [prime_13, prime_2332061])
    (by decide +kernel)
private theorem stops_371092817 : ReachesStop 371092817 :=
  certifiedStep 371092817 4185108867 [(8867, 1), (41851, 1)]
    (by decide +kernel) (by simp [prime_8867, prime_41851])
    (by decide +kernel) stops_4185108867
private theorem stops_339214091 : ReachesStop 339214091 :=
  certifiedStep 339214091 18101874111 [(181, 1), (1874111, 1)]
    (by decide +kernel) (by simp [prime_181, prime_1874111])
    (by decide +kernel) stops_18101874111
private theorem stops_306997518 : ReachesStop 306997518 :=
  certifiedStep 306997518 5116625306 [(2, 1), (3, 1), (53, 1), (965401, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_53, prime_965401])
    (by decide +kernel) stops_5116625306
private theorem stops_306365721 : ReachesStop 306365721 :=
  certifiedStep 306365721 3533630867 [(3, 1), (17, 2), (449, 1), (787, 1)]
    (by decide +kernel) (by simp [prime_3, prime_17, prime_449, prime_787])
    (by decide +kernel) stops_3533630867
private theorem stops_305672641 : ReachesStop 305672641 :=
  certifiedStep 305672641 3469610881 [(881, 1), (346961, 1)]
    (by decide +kernel) (by simp [prime_881, prime_346961])
    (by decide +kernel) stops_3469610881
private theorem stops_253919083 : ReachesStop 253919083 :=
  certifiedStep 253919083 15701617319 [(11, 1), (157, 1), (147029, 1)]
    (by decide +kernel) (by simp [prime_11, prime_157, prime_147029])
    (by decide +kernel) stops_15701617319
private theorem stops_230628561 : ReachesStop 230628561 :=
  certifiedStep 230628561 2479877093 [(3, 1), (29, 1), (31, 1), (85513, 1)]
    (by decide +kernel) (by simp [prime_3, prime_29, prime_31, prime_85513])
    (by decide +kernel) stops_2479877093
private theorem stops_222630843 : ReachesStop 222630843 :=
  certifiedStop 222630843 [(3, 1), (74210281, 1)]
    (by decide +kernel) (by simp [prime_3, prime_74210281])
    (by decide +kernel)
private theorem stops_199021893 : ReachesStop 199021893 :=
  certifiedStep 199021893 2109477233 [(3, 1), (7, 1), (9477233, 1)]
    (by decide +kernel) (by simp [prime_3, prime_7, prime_9477233])
    (by decide +kernel) stops_2109477233
private theorem stops_190216313 : ReachesStop 190216313 :=
  certifiedStep 190216313 2717375907 [(7, 1), (71, 1), (382729, 1)]
    (by decide +kernel) (by simp [prime_7, prime_71, prime_382729])
    (by decide +kernel) stops_2717375907
private theorem stops_138210919 : ReachesStop 138210919 :=
  certifiedStep 138210919 1631770847 [(7, 2), (11, 2), (23311, 1)]
    (by decide +kernel) (by simp [prime_7, prime_11, prime_23311])
    (by decide +kernel) stops_1631770847
private theorem stops_122459109 : ReachesStop 122459109 :=
  certifiedStop 122459109 [(3, 1), (17, 1), (2401159, 1)]
    (by decide +kernel) (by simp [prime_3, prime_17, prime_2401159])
    (by decide +kernel)
private theorem stops_118290931 : ReachesStop 118290931 :=
  certifiedStep 118290931 1210977611 [(11, 2), (977611, 1)]
    (by decide +kernel) (by simp [prime_11, prime_977611])
    (by decide +kernel) stops_1210977611
private theorem stops_110336787 : ReachesStop 110336787 :=
  certifiedStep 110336787 1114513099 [(3, 2), (11, 1), (523, 1), (2131, 1)]
    (by decide +kernel) (by simp [prime_3, prime_11, prime_523, prime_2131])
    (by decide +kernel) stops_1114513099
private theorem stops_64410972 : ReachesStop 64410972 :=
  certifiedStep 64410972 1160555267 [(2, 2), (3, 1), (29, 1), (185089, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_29, prime_185089])
    (by decide +kernel) stops_1160555267
private theorem stops_56307651 : ReachesStop 56307651 :=
  certifiedStep 56307651 1137049523 [(3, 1), (379, 1), (49523, 1)]
    (by decide +kernel) (by simp [prime_3, prime_379, prime_49523])
    (by decide +kernel) stops_1137049523
private theorem stops_51479099 : ReachesStop 51479099 :=
  certifiedStep 51479099 707354157 [(7, 1), (37, 1), (198761, 1)]
    (by decide +kernel) (by simp [prime_7, prime_37, prime_198761])
    (by decide +kernel) stops_707354157
private theorem stops_50923741 : ReachesStop 50923741 :=
  certifiedStep 50923741 1104629431 [(11, 1), (4629431, 1)]
    (by decide +kernel) (by simp [prime_11, prime_4629431])
    (by decide +kernel) stops_1104629431
private theorem stops_50821517 : ReachesStop 50821517 :=
  certifiedStep 50821517 1758530289 [(17, 2), (175853, 1)]
    (by decide +kernel) (by simp [prime_17, prime_175853])
    (by decide +kernel) stops_1758530289
private theorem stops_43061793 : ReachesStop 43061793 :=
  certifiedStep 43061793 1435393103 [(3, 1), (14353931, 1)]
    (by decide +kernel) (by simp [prime_3, prime_14353931])
    (by decide +kernel) stops_1435393103
private theorem stops_35907393 : ReachesStop 35907393 :=
  certifiedStep 35907393 1196913103 [(3, 1), (23, 1), (31, 1), (16787, 1)]
    (by decide +kernel) (by simp [prime_3, prime_23, prime_31, prime_16787])
    (by decide +kernel) stops_1196913103
private theorem stops_35470647 : ReachesStop 35470647 :=
  certifiedStep 35470647 394118309 [(3, 2), (3941183, 1)]
    (by decide +kernel) (by simp [prime_3, prime_3941183])
    (by decide +kernel) stops_394118309
private theorem stops_34435107 : ReachesStop 34435107 :=
  certifiedStep 34435107 371092817 [(3, 2), (7, 1), (53, 1), (10313, 1)]
    (by decide +kernel) (by simp [prime_3, prime_7, prime_53, prime_10313])
    (by decide +kernel) stops_371092817
private theorem stops_33493039 : ReachesStop 33493039 :=
  certifiedStop 33493039 [(223, 1), (150193, 1)]
    (by decide +kernel) (by simp [prime_223, prime_150193])
    (by decide +kernel)
private theorem stops_33488707 : ReachesStop 33488707 :=
  certifiedStep 33488707 490683443 [(7, 2), (29, 1), (23567, 1)]
    (by decide +kernel) (by simp [prime_7, prime_29, prime_23567])
    (by decide +kernel) stops_490683443
private theorem stops_30868474 : ReachesStop 30868474 :=
  certifiedStep 30868474 339214091 [(2, 1), (7, 1), (13, 1), (169607, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_13, prime_169607])
    (by decide +kernel) stops_339214091
private theorem stops_30423413 : ReachesStop 30423413 :=
  certifiedStop 30423413 [(30423413, 1)]
    (by decide +kernel) (by simp [prime_30423413])
    (by decide +kernel)
private theorem stops_28823083 : ReachesStop 28823083 :=
  certifiedStep 28823083 1148330251 [(251, 1), (114833, 1)]
    (by decide +kernel) (by simp [prime_251, prime_114833])
    (by decide +kernel) stops_1148330251
private theorem stops_24786109 : ReachesStop 24786109 :=
  certifiedStop 24786109 [(24786109, 1)]
    (by decide +kernel) (by simp [prime_24786109])
    (by decide +kernel)
private theorem stops_24345309 : ReachesStop 24345309 :=
  certifiedStep 24345309 477359051 [(3, 1), (17, 1), (477359, 1)]
    (by decide +kernel) (by simp [prime_3, prime_17, prime_477359])
    (by decide +kernel) stops_477359051
private theorem stops_21075277 : ReachesStop 21075277 :=
  certifiedStep 21075277 253919083 [(83, 1), (253919, 1)]
    (by decide +kernel) (by simp [prime_83, prime_253919])
    (by decide +kernel) stops_253919083
private theorem stops_20992554 : ReachesStop 20992554 :=
  certifiedStep 20992554 306997518 [(2, 1), (3, 3), (11, 1), (59, 1), (599, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_11, prime_59, prime_599])
    (by decide +kernel) stops_306997518
private theorem stops_19097163 : ReachesStop 19097163 :=
  certifiedStep 19097163 306365721 [(3, 2), (2121907, 1)]
    (by decide +kernel) (by simp [prime_3, prime_2121907])
    (by decide +kernel) stops_306365721
private theorem stops_18767709 : ReachesStop 18767709 :=
  certifiedStep 18767709 222630843 [(3, 2), (41, 1), (181, 1), (281, 1)]
    (by decide +kernel) (by simp [prime_3, prime_41, prime_181, prime_281])
    (by decide +kernel) stops_222630843
private theorem stops_18107519 : ReachesStop 18107519 :=
  certifiedStop 18107519 [(2083, 1), (8693, 1)]
    (by decide +kernel) (by simp [prime_2083, prime_8693])
    (by decide +kernel)
private theorem stops_17770961 : ReachesStop 17770961 :=
  certifiedStep 17770961 1301366997 [(13, 1), (1366997, 1)]
    (by decide +kernel) (by simp [prime_13, prime_1366997])
    (by decide +kernel) stops_1301366997
private theorem stops_17017923 : ReachesStop 17017923 :=
  certifiedStep 17017923 305672641 [(3, 1), (13, 1), (436357, 1)]
    (by decide +kernel) (by simp [prime_3, prime_13, prime_436357])
    (by decide +kernel) stops_305672641
private theorem stops_14456903 : ReachesStop 14456903 :=
  certifiedStep 14456903 230628561 [(23, 1), (628561, 1)]
    (by decide +kernel) (by simp [prime_23, prime_628561])
    (by decide +kernel) stops_230628561
private theorem stops_12701499 : ReachesStop 12701499 :=
  certifiedStep 12701499 138210919 [(3, 1), (17, 1), (271, 1), (919, 1)]
    (by decide +kernel) (by simp [prime_3, prime_17, prime_271, prime_919])
    (by decide +kernel) stops_138210919
private theorem stops_12557109 : ReachesStop 12557109 :=
  certifiedStop 12557109 [(3, 1), (4185703, 1)]
    (by decide +kernel) (by simp [prime_3, prime_4185703])
    (by decide +kernel)
private theorem stops_11021319 : ReachesStop 11021319 :=
  certifiedStep 11021319 122459109 [(3, 3), (408197, 1)]
    (by decide +kernel) (by simp [prime_3, prime_408197])
    (by decide +kernel) stops_122459109
private theorem stops_11012799 : ReachesStop 11012799 :=
  certifiedStep 11012799 118290931 [(3, 1), (7, 2), (19, 1), (3943, 1)]
    (by decide +kernel) (by simp [prime_3, prime_7, prime_19, prime_3943])
    (by decide +kernel) stops_118290931
private theorem stops_6260652 : ReachesStop 6260652 :=
  certifiedStep 6260652 64410972 [(2, 2), (3, 6), (19, 1), (113, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_19, prime_113])
    (by decide +kernel) stops_64410972
private theorem stops_5305843 : ReachesStop 5305843 :=
  certifiedStop 5305843 [(1721, 1), (3083, 1)]
    (by decide +kernel) (by simp [prime_1721, prime_3083])
    (by decide +kernel)
private theorem stops_5147059 : ReachesStop 5147059 :=
  certifiedStop 5147059 [(5147059, 1)]
    (by decide +kernel) (by simp [prime_5147059])
    (by decide +kernel)
private theorem stops_5096421 : ReachesStop 5096421 :=
  certifiedStep 5096421 51479099 [(3, 2), (11, 1), (51479, 1)]
    (by decide +kernel) (by simp [prime_3, prime_11, prime_51479])
    (by decide +kernel) stops_51479099
private theorem stops_4793077 : ReachesStop 4793077 :=
  certifiedStop 4793077 [(4793077, 1)]
    (by decide +kernel) (by simp [prime_4793077])
    (by decide +kernel)
private theorem stops_4618705 : ReachesStop 4618705 :=
  certifiedStep 4618705 50923741 [(5, 1), (7, 1), (13, 1), (10151, 1)]
    (by decide +kernel) (by simp [prime_5, prime_7, prime_13, prime_10151])
    (by decide +kernel) stops_50923741
private theorem stops_4356707 : ReachesStop 4356707 :=
  certifiedStep 4356707 199021893 [(199, 1), (21893, 1)]
    (by decide +kernel) (by simp [prime_199, prime_21893])
    (by decide +kernel) stops_199021893
private theorem stops_4307513 : ReachesStop 4307513 :=
  certifiedStep 4307513 56307651 [(7, 1), (563, 1), (1093, 1)]
    (by decide +kernel) (by simp [prime_7, prime_563, prime_1093])
    (by decide +kernel) stops_56307651
private theorem stops_4109947 : ReachesStop 4109947 :=
  certifiedStep 4109947 190216313 [(19, 1), (199, 1), (1087, 1)]
    (by decide +kernel) (by simp [prime_19, prime_199, prime_1087])
    (by decide +kernel) stops_190216313
private theorem stops_4107585 : ReachesStop 4107585 :=
  certifiedStep 4107585 50821517 [(3, 1), (5, 1), (41, 1), (6679, 1)]
    (by decide +kernel) (by simp [prime_3, prime_5, prime_41, prime_6679])
    (by decide +kernel) stops_50821517
private theorem stops_3981053 : ReachesStop 3981053 :=
  certifiedStop 3981053 [(103, 1), (38651, 1)]
    (by decide +kernel) (by simp [prime_103, prime_38651])
    (by decide +kernel)
private theorem stops_3708293 : ReachesStop 3708293 :=
  certifiedStop 3708293 [(3708293, 1)]
    (by decide +kernel) (by simp [prime_3708293])
    (by decide +kernel)
private theorem stops_3704657 : ReachesStop 3704657 :=
  certifiedStep 3704657 110336787 [(11, 2), (17, 1), (1801, 1)]
    (by decide +kernel) (by simp [prime_11, prime_17, prime_1801])
    (by decide +kernel) stops_110336787
private theorem stops_3258707 : ReachesStop 3258707 :=
  certifiedStop 3258707 [(3258707, 1)]
    (by decide +kernel) (by simp [prime_3258707])
    (by decide +kernel)
private theorem stops_3226909 : ReachesStop 3226909 :=
  certifiedStop 3226909 [(7, 1), (460987, 1)]
    (by decide +kernel) (by simp [prime_7, prime_460987])
    (by decide +kernel)
private theorem stops_3069551 : ReachesStop 3069551 :=
  certifiedStop 3069551 [(3069551, 1)]
    (by decide +kernel) (by simp [prime_3069551])
    (by decide +kernel)
private theorem stops_2704567 : ReachesStop 2704567 :=
  certifiedStop 2704567 [(2704567, 1)]
    (by decide +kernel) (by simp [prime_2704567])
    (by decide +kernel)
private theorem stops_2657099 : ReachesStop 2657099 :=
  certifiedStep 2657099 43061793 [(43, 1), (61, 1), (1013, 1)]
    (by decide +kernel) (by simp [prime_43, prime_61, prime_1013])
    (by decide +kernel) stops_43061793
private theorem stops_2654087 : ReachesStop 2654087 :=
  certifiedStep 2654087 35907393 [(359, 1), (7393, 1)]
    (by decide +kernel) (by simp [prime_359, prime_7393])
    (by decide +kernel) stops_35907393
private theorem stops_2605422 : ReachesStop 2605422 :=
  certifiedStep 2605422 30868474 [(2, 1), (3, 1), (434237, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_434237])
    (by decide +kernel) stops_30868474
private theorem stops_2410457 : ReachesStop 2410457 :=
  certifiedStep 2410457 34435107 [(7, 2), (49193, 1)]
    (by decide +kernel) (by simp [prime_7, prime_49193])
    (by decide +kernel) stops_34435107
private theorem stops_2392309 : ReachesStop 2392309 :=
  certifiedStep 2392309 28823083 [(19, 1), (37, 1), (41, 1), (83, 1)]
    (by decide +kernel) (by simp [prime_19, prime_37, prime_41, prime_83])
    (by decide +kernel) stops_28823083
private theorem stops_2344209 : ReachesStop 2344209 :=
  certifiedStep 2344209 33488707 [(3, 1), (7, 2), (37, 1), (431, 1)]
    (by decide +kernel) (by simp [prime_3, prime_7, prime_37, prime_431])
    (by decide +kernel) stops_33488707
private theorem stops_2294909 : ReachesStop 2294909 :=
  certifiedStep 2294909 35470647 [(647, 1), (3547, 1)]
    (by decide +kernel) (by simp [prime_647, prime_3547])
    (by decide +kernel) stops_35470647
private theorem stops_2230749 : ReachesStop 2230749 :=
  certifiedStep 2230749 24786109 [(3, 2), (71, 1), (3491, 1)]
    (by decide +kernel) (by simp [prime_3, prime_71, prime_3491])
    (by decide +kernel) stops_24786109
private theorem stops_2191077 : ReachesStop 2191077 :=
  certifiedStep 2191077 24345309 [(3, 3), (7, 1), (11593, 1)]
    (by decide +kernel) (by simp [prime_3, prime_7, prime_11593])
    (by decide +kernel) stops_24345309
private theorem stops_2130981 : ReachesStop 2130981 :=
  certifiedStop 2130981 [(3, 1), (710327, 1)]
    (by decide +kernel) (by simp [prime_3, prime_710327])
    (by decide +kernel)
private theorem stops_2074546 : ReachesStop 2074546 :=
  certifiedStop 2074546 [(2, 1), (1037273, 1)]
    (by decide +kernel) (by simp [prime_2, prime_1037273])
    (by decide +kernel)
private theorem stops_1985108 : ReachesStop 1985108 :=
  certifiedStep 1985108 20992554 [(2, 2), (29, 1), (109, 1), (157, 1)]
    (by decide +kernel) (by simp [prime_2, prime_29, prime_109, prime_157])
    (by decide +kernel) stops_20992554
private theorem stops_1970359 : ReachesStop 1970359 :=
  certifiedStop 1970359 [(1970359, 1)]
    (by decide +kernel) (by simp [prime_1970359])
    (by decide +kernel)
private theorem stops_1846097 : ReachesStop 1846097 :=
  certifiedStep 1846097 19097163 [(11, 3), (19, 1), (73, 1)]
    (by decide +kernel) (by simp [prime_11, prime_19, prime_73])
    (by decide +kernel) stops_19097163
private theorem stops_1707697 : ReachesStop 1707697 :=
  certifiedStep 1707697 17770961 [(31, 2), (1777, 1)]
    (by decide +kernel) (by simp [prime_31, prime_1777])
    (by decide +kernel) stops_17770961
private theorem stops_1689093 : ReachesStop 1689093 :=
  certifiedStep 1689093 18767709 [(3, 6), (7, 1), (331, 1)]
    (by decide +kernel) (by simp [prime_3, prime_7, prime_331])
    (by decide +kernel) stops_18767709
private theorem stops_1610813 : ReachesStop 1610813 :=
  certifiedStop 1610813 [(1610813, 1)]
    (by decide +kernel) (by simp [prime_1610813])
    (by decide +kernel)
private theorem stops_1580817 : ReachesStop 1580817 :=
  certifiedStep 1580817 21075277 [(3, 1), (7, 1), (75277, 1)]
    (by decide +kernel) (by simp [prime_3, prime_7, prime_75277])
    (by decide +kernel) stops_21075277
private theorem stops_1360939 : ReachesStop 1360939 :=
  certifiedStep 1360939 18107519 [(73, 1), (103, 1), (181, 1)]
    (by decide +kernel) (by simp [prime_73, prime_103, prime_181])
    (by decide +kernel) stops_18107519
private theorem stops_1319023 : ReachesStop 1319023 :=
  certifiedStop 1319023 [(1319023, 1)]
    (by decide +kernel) (by simp [prime_1319023])
    (by decide +kernel)
private theorem stops_1306227 : ReachesStop 1306227 :=
  certifiedStep 1306227 33493039 [(3, 1), (13, 1), (33493, 1)]
    (by decide +kernel) (by simp [prime_3, prime_13, prime_33493])
    (by decide +kernel) stops_33493039
private theorem stops_1270239 : ReachesStop 1270239 :=
  certifiedStep 1270239 30423413 [(3, 1), (423413, 1)]
    (by decide +kernel) (by simp [prime_3, prime_423413])
    (by decide +kernel) stops_30423413
private theorem stops_1130139 : ReachesStop 1130139 :=
  certifiedStep 1130139 12557109 [(3, 3), (19, 1), (2203, 1)]
    (by decide +kernel) (by simp [prime_3, prime_19, prime_2203])
    (by decide +kernel) stops_12557109
private theorem stops_1104119 : ReachesStop 1104119 :=
  certifiedStop 1104119 [(1104119, 1)]
    (by decide +kernel) (by simp [prime_1104119])
    (by decide +kernel)
private theorem stops_482105 : ReachesStop 482105 :=
  certifiedStep 482105 5096421 [(5, 1), (13, 1), (7417, 1)]
    (by decide +kernel) (by simp [prime_5, prime_13, prime_7417])
    (by decide +kernel) stops_5096421
private theorem stops_433707 : ReachesStop 433707 :=
  certifiedStep 433707 14456903 [(3, 1), (144569, 1)]
    (by decide +kernel) (by simp [prime_3, prime_144569])
    (by decide +kernel) stops_14456903
private theorem stops_408152 : ReachesStop 408152 :=
  certifiedStep 408152 6260652 [(2, 3), (163, 1), (313, 1)]
    (by decide +kernel) (by simp [prime_2, prime_163, prime_313])
    (by decide +kernel) stops_6260652
private theorem stops_407827 : ReachesStop 407827 :=
  certifiedStep 407827 4109947 [(7, 3), (29, 1), (41, 1)]
    (by decide +kernel) (by simp [prime_7, prime_29, prime_41])
    (by decide +kernel) stops_4109947
private theorem stops_369061 : ReachesStop 369061 :=
  certifiedStep 369061 4793077 [(7, 1), (11, 1), (4793, 1)]
    (by decide +kernel) (by simp [prime_7, prime_11, prime_4793])
    (by decide +kernel) stops_4793077
private theorem stops_365077 : ReachesStop 365077 :=
  certifiedStop 365077 [(181, 1), (2017, 1)]
    (by decide +kernel) (by simp [prime_181, prime_2017])
    (by decide +kernel)
private theorem stops_323059 : ReachesStop 323059 :=
  certifiedStep 323059 4307513 [(11, 1), (43, 1), (683, 1)]
    (by decide +kernel) (by simp [prime_11, prime_43, prime_683])
    (by decide +kernel) stops_4307513
private theorem stops_310985 : ReachesStop 310985 :=
  certifiedStep 310985 4107585 [(5, 1), (37, 1), (41, 2)]
    (by decide +kernel) (by simp [prime_5, prime_37, prime_41])
    (by decide +kernel) stops_4107585
private theorem stops_310979 : ReachesStop 310979 :=
  certifiedStop 310979 [(101, 1), (3079, 1)]
    (by decide +kernel) (by simp [prime_101, prime_3079])
    (by decide +kernel)
private theorem stops_309679 : ReachesStop 309679 :=
  certifiedStep 309679 5305843 [(53, 1), (5843, 1)]
    (by decide +kernel) (by simp [prime_53, prime_5843])
    (by decide +kernel) stops_5305843
private theorem stops_306847 : ReachesStop 306847 :=
  certifiedStop 306847 [(306847, 1)]
    (by decide +kernel) (by simp [prime_306847])
    (by decide +kernel)
private theorem stops_306841 : ReachesStop 306841 :=
  certifiedStep 306841 3708293 [(37, 1), (8293, 1)]
    (by decide +kernel) (by simp [prime_37, prime_8293])
    (by decide +kernel) stops_3708293
private theorem stops_305687 : ReachesStop 305687 :=
  certifiedStop 305687 [(43, 1), (7109, 1)]
    (by decide +kernel) (by simp [prime_43, prime_7109])
    (by decide +kernel)
private theorem stops_304969 : ReachesStop 304969 :=
  certifiedStep 304969 4356707 [(7, 1), (19, 1), (2293, 1)]
    (by decide +kernel) (by simp [prime_7, prime_19, prime_2293])
    (by decide +kernel) stops_4356707
private theorem stops_304691 : ReachesStop 304691 :=
  certifiedStep 304691 17017923 [(17, 1), (17923, 1)]
    (by decide +kernel) (by simp [prime_17, prime_17923])
    (by decide +kernel) stops_17017923
private theorem stops_303673 : ReachesStop 303673 :=
  certifiedStep 303673 5147059 [(59, 1), (5147, 1)]
    (by decide +kernel) (by simp [prime_59, prime_5147])
    (by decide +kernel) stops_5147059
private theorem stops_290421 : ReachesStop 290421 :=
  certifiedStep 290421 3226909 [(3, 2), (23, 2), (61, 1)]
    (by decide +kernel) (by simp [prime_3, prime_23, prime_61])
    (by decide +kernel) stops_3226909
private theorem stops_263043 : ReachesStop 263043 :=
  certifiedStep 263043 2657099 [(3, 2), (11, 1), (2657, 1)]
    (by decide +kernel) (by simp [prime_3, prime_11, prime_2657])
    (by decide +kernel) stops_2657099
private theorem stops_234509 : ReachesStop 234509 :=
  certifiedStep 234509 11021319 [(11, 1), (21319, 1)]
    (by decide +kernel) (by simp [prime_11, prime_21319])
    (by decide +kernel) stops_11021319
private theorem stops_230935 : ReachesStop 230935 :=
  certifiedStep 230935 4618705 [(5, 1), (46187, 1)]
    (by decide +kernel) (by simp [prime_5, prime_46187])
    (by decide +kernel) stops_4618705
private theorem stops_230898 : ReachesStop 230898 :=
  certifiedStep 230898 2654087 [(2, 1), (3, 1), (29, 1), (1327, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_29, prime_1327])
    (by decide +kernel) stops_2654087
private theorem stops_228309 : ReachesStop 228309 :=
  certifiedStop 228309 [(3, 1), (76103, 1)]
    (by decide +kernel) (by simp [prime_3, prime_76103])
    (by decide +kernel)
private theorem stops_228109 : ReachesStop 228109 :=
  certifiedStep 228109 3258707 [(7, 1), (32587, 1)]
    (by decide +kernel) (by simp [prime_7, prime_32587])
    (by decide +kernel) stops_3258707
private theorem stops_220933 : ReachesStop 220933 :=
  certifiedStop 220933 [(220933, 1)]
    (by decide +kernel) (by simp [prime_220933])
    (by decide +kernel)
private theorem stops_220823 : ReachesStop 220823 :=
  certifiedStop 220823 [(23, 1), (9601, 1)]
    (by decide +kernel) (by simp [prime_23, prime_9601])
    (by decide +kernel)
private theorem stops_215307 : ReachesStop 215307 :=
  certifiedStep 215307 2392309 [(3, 2), (47, 1), (509, 1)]
    (by decide +kernel) (by simp [prime_3, prime_47, prime_509])
    (by decide +kernel) stops_2392309
private theorem stops_210993 : ReachesStop 210993 :=
  certifiedStep 210993 3981053 [(3, 1), (53, 1), (1327, 1)]
    (by decide +kernel) (by simp [prime_3, prime_53, prime_1327])
    (by decide +kernel) stops_3981053
private theorem stops_210978 : ReachesStop 210978 :=
  certifiedStep 210978 2344209 [(2, 1), (3, 3), (3907, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_3907])
    (by decide +kernel) stops_2344209
private theorem stops_208953 : ReachesStop 208953 :=
  certifiedStep 208953 2130981 [(3, 3), (71, 1), (109, 1)]
    (by decide +kernel) (by simp [prime_3, prime_71, prime_109])
    (by decide +kernel) stops_2130981
private theorem stops_208653 : ReachesStop 208653 :=
  certifiedStep 208653 3069551 [(3, 1), (157, 1), (443, 1)]
    (by decide +kernel) (by simp [prime_3, prime_157, prime_443])
    (by decide +kernel) stops_3069551
private theorem stops_206541 : ReachesStop 206541 :=
  certifiedStep 206541 2294909 [(3, 2), (53, 1), (433, 1)]
    (by decide +kernel) (by simp [prime_3, prime_53, prime_433])
    (by decide +kernel) stops_2294909
private theorem stops_191077 : ReachesStop 191077 :=
  certifiedStop 191077 [(109, 1), (1753, 1)]
    (by decide +kernel) (by simp [prime_109, prime_1753])
    (by decide +kernel)
private theorem stops_190373 : ReachesStop 190373 :=
  certifiedStep 190373 12701499 [(127, 1), (1499, 1)]
    (by decide +kernel) (by simp [prime_127, prime_1499])
    (by decide +kernel) stops_12701499
private theorem stops_179062 : ReachesStop 179062 :=
  certifiedStep 179062 1846097 [(2, 1), (13, 1), (71, 1), (97, 1)]
    (by decide +kernel) (by simp [prime_2, prime_13, prime_71, prime_97])
    (by decide +kernel) stops_1846097
private theorem stops_172309 : ReachesStop 172309 :=
  certifiedStep 172309 3704657 [(37, 1), (4657, 1)]
    (by decide +kernel) (by simp [prime_37, prime_4657])
    (by decide +kernel) stops_3704657
private theorem stops_170767 : ReachesStop 170767 :=
  certifiedStop 170767 [(170767, 1)]
    (by decide +kernel) (by simp [prime_170767])
    (by decide +kernel)
private theorem stops_168707 : ReachesStop 168707 :=
  certifiedStep 168707 2191077 [(7, 2), (11, 1), (313, 1)]
    (by decide +kernel) (by simp [prime_7, prime_11, prime_313])
    (by decide +kernel) stops_2191077
private theorem stops_167027 : ReachesStop 167027 :=
  certifiedStep 167027 2230749 [(7, 1), (107, 1), (223, 1)]
    (by decide +kernel) (by simp [prime_7, prime_107, prime_223])
    (by decide +kernel) stops_2230749
private theorem stops_158808 : ReachesStop 158808 :=
  certifiedStep 158808 1985108 [(2, 3), (3, 1), (13, 1), (509, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_13, prime_509])
    (by decide +kernel) stops_1985108
private theorem stops_157077 : ReachesStop 157077 :=
  certifiedStep 157077 1689093 [(3, 2), (31, 1), (563, 1)]
    (by decide +kernel) (by simp [prime_3, prime_31, prime_563])
    (by decide +kernel) stops_1689093
private theorem stops_149092 : ReachesStop 149092 :=
  certifiedStep 149092 2074546 [(2, 2), (37273, 1)]
    (by decide +kernel) (by simp [prime_2, prime_37273])
    (by decide +kernel) stops_2074546
private theorem stops_147089 : ReachesStop 147089 :=
  certifiedStop 147089 [(147089, 1)]
    (by decide +kernel) (by simp [prime_147089])
    (by decide +kernel)
private theorem stops_140972 : ReachesStop 140972 :=
  certifiedStep 140972 2605422 [(2, 2), (13, 1), (2711, 1)]
    (by decide +kernel) (by simp [prime_2, prime_13, prime_2711])
    (by decide +kernel) stops_2605422
private theorem stops_140789 : ReachesStop 140789 :=
  certifiedStep 140789 11012799 [(11, 1), (12799, 1)]
    (by decide +kernel) (by simp [prime_11, prime_12799])
    (by decide +kernel) stops_11012799
private theorem stops_130893 : ReachesStop 130893 :=
  certifiedStep 130893 1610813 [(3, 1), (7, 1), (23, 1), (271, 1)]
    (by decide +kernel) (by simp [prime_3, prime_7, prime_23, prime_271])
    (by decide +kernel) stops_1610813
private theorem stops_130849 : ReachesStop 130849 :=
  certifiedStep 130849 1707697 [(17, 1), (43, 1), (179, 1)]
    (by decide +kernel) (by simp [prime_17, prime_43, prime_179])
    (by decide +kernel) stops_1707697
private theorem stops_129086 : ReachesStop 129086 :=
  certifiedStep 129086 1580817 [(2, 1), (19, 1), (43, 1), (79, 1)]
    (by decide +kernel) (by simp [prime_2, prime_19, prime_43, prime_79])
    (by decide +kernel) stops_1580817
private theorem stops_127704 : ReachesStop 127704 :=
  certifiedStep 127704 1360939 [(2, 3), (3, 1), (17, 1), (313, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_17, prime_313])
    (by decide +kernel) stops_1360939
private theorem stops_123309 : ReachesStop 123309 :=
  certifiedStep 123309 2704567 [(3, 3), (4567, 1)]
    (by decide +kernel) (by simp [prime_3, prime_4567])
    (by decide +kernel) stops_2704567
private theorem stops_110137 : ReachesStop 110137 :=
  certifiedStep 110137 2410457 [(241, 1), (457, 1)]
    (by decide +kernel) (by simp [prime_241, prime_457])
    (by decide +kernel) stops_2410457
private theorem stops_80951 : ReachesStop 80951 :=
  certifiedStep 80951 1306227 [(13, 2), (479, 1)]
    (by decide +kernel) (by simp [prime_13, prime_479])
    (by decide +kernel) stops_1306227
private theorem stops_70723 : ReachesStop 70723 :=
  certifiedStep 70723 1970359 [(197, 1), (359, 1)]
    (by decide +kernel) (by simp [prime_197, prime_359])
    (by decide +kernel) stops_1970359
private theorem stops_50821 : ReachesStop 50821 :=
  certifiedStop 50821 [(50821, 1)]
    (by decide +kernel) (by simp [prime_50821])
    (by decide +kernel)
private theorem stops_45309 : ReachesStop 45309 :=
  certifiedStep 45309 1104119 [(3, 1), (11, 1), (1373, 1)]
    (by decide +kernel) (by simp [prime_3, prime_11, prime_1373])
    (by decide +kernel) stops_1104119
private theorem stops_32608 : ReachesStop 32608 :=
  certifiedStep 32608 408152 [(2, 5), (1019, 1)]
    (by decide +kernel) (by simp [prime_2, prime_1019])
    (by decide +kernel) stops_408152
private theorem stops_31308 : ReachesStop 31308 :=
  certifiedStep 31308 407827 [(2, 2), (3, 1), (2609, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_2609])
    (by decide +kernel) stops_407827
private theorem stops_30535 : ReachesStop 30535 :=
  certifiedStep 30535 310985 [(5, 1), (31, 1), (197, 1)]
    (by decide +kernel) (by simp [prime_5, prime_31, prime_197])
    (by decide +kernel) stops_310985
private theorem stops_30359 : ReachesStop 30359 :=
  certifiedStep 30359 433707 [(7, 1), (4337, 1)]
    (by decide +kernel) (by simp [prime_7, prime_4337])
    (by decide +kernel) stops_433707
private theorem stops_30353 : ReachesStop 30353 :=
  certifiedStep 30353 1270239 [(127, 1), (239, 1)]
    (by decide +kernel) (by simp [prime_127, prime_239])
    (by decide +kernel) stops_1270239
private theorem stops_30349 : ReachesStop 30349 :=
  certifiedStep 30349 310979 [(11, 1), (31, 1), (89, 1)]
    (by decide +kernel) (by simp [prime_11, prime_31, prime_89])
    (by decide +kernel) stops_310979
private theorem stops_30347 : ReachesStop 30347 :=
  certifiedStop 30347 [(30347, 1)]
    (by decide +kernel) (by simp [prime_30347])
    (by decide +kernel)
private theorem stops_30337 : ReachesStop 30337 :=
  certifiedStep 30337 1319023 [(23, 1), (1319, 1)]
    (by decide +kernel) (by simp [prime_23, prime_1319])
    (by decide +kernel) stops_1319023
private theorem stops_29037 : ReachesStop 29037 :=
  certifiedStep 29037 309679 [(3, 1), (9679, 1)]
    (by decide +kernel) (by simp [prime_3, prime_9679])
    (by decide +kernel) stops_309679
private theorem stops_28105 : ReachesStop 28105 :=
  certifiedStep 28105 365077 [(5, 1), (7, 1), (11, 1), (73, 1)]
    (by decide +kernel) (by simp [prime_5, prime_7, prime_11, prime_73])
    (by decide +kernel) stops_365077
private theorem stops_24105 : ReachesStop 24105 :=
  certifiedStep 24105 482105 [(3, 1), (5, 1), (1607, 1)]
    (by decide +kernel) (by simp [prime_3, prime_5, prime_1607])
    (by decide +kernel) stops_482105
private theorem stops_22509 : ReachesStop 22509 :=
  certifiedStep 22509 369061 [(3, 2), (41, 1), (61, 1)]
    (by decide +kernel) (by simp [prime_3, prime_41, prime_61])
    (by decide +kernel) stops_369061
private theorem stops_21505 : ReachesStop 21505 :=
  certifiedStep 21505 230935 [(5, 1), (11, 1), (17, 1), (23, 1)]
    (by decide +kernel) (by simp [prime_5, prime_11, prime_17, prime_23])
    (by decide +kernel) stops_230935
private theorem stops_21105 : ReachesStop 21105 :=
  certifiedStep 21105 234509 [(3, 2), (5, 1), (7, 1), (67, 1)]
    (by decide +kernel) (by simp [prime_3, prime_5, prime_7, prime_67])
    (by decide +kernel) stops_234509
private theorem stops_20853 : ReachesStop 20853 :=
  certifiedStep 20853 210993 [(3, 2), (7, 1), (331, 1)]
    (by decide +kernel) (by simp [prime_3, prime_7, prime_331])
    (by decide +kernel) stops_210993
private theorem stops_20753 : ReachesStop 20753 :=
  certifiedStop 20753 [(20753, 1)]
    (by decide +kernel) (by simp [prime_20753])
    (by decide +kernel)
private theorem stops_20654 : ReachesStop 20654 :=
  certifiedStep 20654 230898 [(2, 1), (23, 1), (449, 1)]
    (by decide +kernel) (by simp [prime_2, prime_23, prime_449])
    (by decide +kernel) stops_230898
private theorem stops_20547 : ReachesStop 20547 :=
  certifiedStep 20547 228309 [(3, 3), (761, 1)]
    (by decide +kernel) (by simp [prime_3, prime_761])
    (by decide +kernel) stops_228309
private theorem stops_20542 : ReachesStop 20542 :=
  certifiedStop 20542 [(2, 1), (10271, 1)]
    (by decide +kernel) (by simp [prime_2, prime_10271])
    (by decide +kernel)
private theorem stops_20541 : ReachesStop 20541 :=
  certifiedStep 20541 306847 [(3, 1), (41, 1), (167, 1)]
    (by decide +kernel) (by simp [prime_3, prime_41, prime_167])
    (by decide +kernel) stops_306847
private theorem stops_20538 : ReachesStop 20538 :=
  certifiedStep 20538 210978 [(2, 1), (3, 2), (7, 1), (163, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_7, prime_163])
    (by decide +kernel) stops_210978
private theorem stops_20529 : ReachesStop 20529 :=
  certifiedStep 20529 228109 [(3, 2), (2281, 1)]
    (by decide +kernel) (by simp [prime_3, prime_2281])
    (by decide +kernel) stops_228109
private theorem stops_20526 : ReachesStop 20526 :=
  certifiedStep 20526 220933 [(2, 1), (3, 1), (11, 1), (311, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_11, prime_311])
    (by decide +kernel) stops_220933
private theorem stops_20523 : ReachesStop 20523 :=
  certifiedStep 20523 306841 [(3, 1), (6841, 1)]
    (by decide +kernel) (by simp [prime_3, prime_6841])
    (by decide +kernel) stops_306841
private theorem stops_19057 : ReachesStop 19057 :=
  certifiedStep 19057 323059 [(17, 1), (19, 1), (59, 1)]
    (by decide +kernel) (by simp [prime_17, prime_19, prime_59])
    (by decide +kernel) stops_323059
private theorem stops_18106 : ReachesStop 18106 :=
  certifiedStep 18106 220823 [(2, 1), (11, 1), (823, 1)]
    (by decide +kernel) (by simp [prime_2, prime_11, prime_823])
    (by decide +kernel) stops_220823
private theorem stops_17906 : ReachesStop 17906 :=
  certifiedStep 17906 208953 [(2, 1), (7, 1), (1279, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_1279])
    (by decide +kernel) stops_208953
private theorem stops_17306 : ReachesStop 17306 :=
  certifiedStep 17306 208653 [(2, 1), (17, 1), (509, 1)]
    (by decide +kernel) (by simp [prime_2, prime_17, prime_509])
    (by decide +kernel) stops_208653
private theorem stops_17061 : ReachesStop 17061 :=
  certifiedStep 17061 305687 [(3, 1), (11, 2), (47, 1)]
    (by decide +kernel) (by simp [prime_3, prime_11, prime_47])
    (by decide +kernel) stops_305687
private theorem stops_15707 : ReachesStop 15707 :=
  certifiedStep 15707 1130139 [(113, 1), (139, 1)]
    (by decide +kernel) (by simp [prime_113, prime_139])
    (by decide +kernel) stops_1130139
private theorem stops_15507 : ReachesStop 15507 :=
  certifiedStep 15507 172309 [(3, 2), (1723, 1)]
    (by decide +kernel) (by simp [prime_3, prime_1723])
    (by decide +kernel) stops_172309
private theorem stops_15107 : ReachesStop 15107 :=
  certifiedStop 15107 [(15107, 1)]
    (by decide +kernel) (by simp [prime_15107])
    (by decide +kernel)
private theorem stops_15073 : ReachesStop 15073 :=
  certifiedStop 15073 [(15073, 1)]
    (by decide +kernel) (by simp [prime_15073])
    (by decide +kernel)
private theorem stops_15071 : ReachesStop 15071 :=
  certifiedStep 15071 215307 [(7, 1), (2153, 1)]
    (by decide +kernel) (by simp [prime_7, prime_2153])
    (by decide +kernel) stops_215307
private theorem stops_14907 : ReachesStop 14907 :=
  certifiedStep 14907 304969 [(3, 1), (4969, 1)]
    (by decide +kernel) (by simp [prime_3, prime_4969])
    (by decide +kernel) stops_304969
private theorem stops_14707 : ReachesStop 14707 :=
  certifiedStep 14707 191077 [(7, 1), (11, 1), (191, 1)]
    (by decide +kernel) (by simp [prime_7, prime_11, prime_191])
    (by decide +kernel) stops_191077
private theorem stops_14073 : ReachesStop 14073 :=
  certifiedStep 14073 304691 [(3, 1), (4691, 1)]
    (by decide +kernel) (by simp [prime_3, prime_4691])
    (by decide +kernel) stops_304691
private theorem stops_13708 : ReachesStop 13708 :=
  certifiedStep 13708 149092 [(2, 2), (23, 1), (149, 1)]
    (by decide +kernel) (by simp [prime_2, prime_23, prime_149])
    (by decide +kernel) stops_149092
private theorem stops_13608 : ReachesStop 13608 :=
  certifiedStep 13608 140972 [(2, 3), (3, 5), (7, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_7])
    (by decide +kernel) stops_140972
private theorem stops_13093 : ReachesStop 13093 :=
  certifiedStop 13093 [(13093, 1)]
    (by decide +kernel) (by simp [prime_13093])
    (by decide +kernel)
private theorem stops_13083 : ReachesStop 13083 :=
  certifiedStep 13083 147089 [(3, 1), (7, 2), (89, 1)]
    (by decide +kernel) (by simp [prime_3, prime_7, prime_89])
    (by decide +kernel) stops_147089
private theorem stops_13082 : ReachesStop 13082 :=
  certifiedStep 13082 206541 [(2, 1), (31, 1), (211, 1)]
    (by decide +kernel) (by simp [prime_2, prime_31, prime_211])
    (by decide +kernel) stops_206541
private theorem stops_13039 : ReachesStop 13039 :=
  certifiedStep 13039 170767 [(13, 1), (17, 1), (59, 1)]
    (by decide +kernel) (by simp [prime_13, prime_17, prime_59])
    (by decide +kernel) stops_170767
private theorem stops_12704 : ReachesStop 12704 :=
  certifiedStep 12704 158808 [(2, 5), (397, 1)]
    (by decide +kernel) (by simp [prime_2, prime_397])
    (by decide +kernel) stops_158808
private theorem stops_12209 : ReachesStop 12209 :=
  certifiedStep 12209 290421 [(29, 1), (421, 1)]
    (by decide +kernel) (by simp [prime_29, prime_421])
    (by decide +kernel) stops_290421
private theorem stops_12091 : ReachesStop 12091 :=
  certifiedStop 12091 [(107, 1), (113, 1)]
    (by decide +kernel) (by simp [prime_107, prime_113])
    (by decide +kernel)
private theorem stops_12089 : ReachesStop 12089 :=
  certifiedStep 12089 157077 [(7, 1), (11, 1), (157, 1)]
    (by decide +kernel) (by simp [prime_7, prime_11, prime_157])
    (by decide +kernel) stops_157077
private theorem stops_11909 : ReachesStop 11909 :=
  certifiedStop 11909 [(11909, 1)]
    (by decide +kernel) (by simp [prime_11909])
    (by decide +kernel)
private theorem stops_11809 : ReachesStop 11809 :=
  certifiedStep 11809 168707 [(7, 2), (241, 1)]
    (by decide +kernel) (by simp [prime_7, prime_241])
    (by decide +kernel) stops_168707
private theorem stops_11806 : ReachesStop 11806 :=
  certifiedStop 11806 [(2, 1), (5903, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5903])
    (by decide +kernel)
private theorem stops_11709 : ReachesStop 11709 :=
  certifiedStop 11709 [(3, 2), (1301, 1)]
    (by decide +kernel) (by simp [prime_3, prime_1301])
    (by decide +kernel)
private theorem stops_11609 : ReachesStop 11609 :=
  certifiedStep 11609 130893 [(13, 1), (19, 1), (47, 1)]
    (by decide +kernel) (by simp [prime_13, prime_19, prime_47])
    (by decide +kernel) stops_130893
private theorem stops_11409 : ReachesStop 11409 :=
  certifiedStop 11409 [(3, 1), (3803, 1)]
    (by decide +kernel) (by simp [prime_3, prime_3803])
    (by decide +kernel)
private theorem stops_11309 : ReachesStop 11309 :=
  certifiedStep 11309 263043 [(43, 1), (263, 1)]
    (by decide +kernel) (by simp [prime_43, prime_263])
    (by decide +kernel) stops_263043
private theorem stops_11099 : ReachesStop 11099 :=
  certifiedStop 11099 [(11, 1), (1009, 1)]
    (by decide +kernel) (by simp [prime_11, prime_1009])
    (by decide +kernel)
private theorem stops_11098 : ReachesStop 11098 :=
  certifiedStep 11098 179062 [(2, 1), (31, 1), (179, 1)]
    (by decide +kernel) (by simp [prime_2, prime_31, prime_179])
    (by decide +kernel) stops_179062
private theorem stops_11097 : ReachesStop 11097 :=
  certifiedStep 11097 123309 [(3, 4), (137, 1)]
    (by decide +kernel) (by simp [prime_3, prime_137])
    (by decide +kernel) stops_123309
private theorem stops_11094 : ReachesStop 11094 :=
  certifiedStep 11094 129086 [(2, 1), (3, 1), (43, 2)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_43])
    (by decide +kernel) stops_129086
private theorem stops_11093 : ReachesStop 11093 :=
  certifiedStop 11093 [(11093, 1)]
    (by decide +kernel) (by simp [prime_11093])
    (by decide +kernel)
private theorem stops_11046 : ReachesStop 11046 :=
  certifiedStep 11046 140789 [(2, 1), (3, 1), (7, 1), (263, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_7, prime_263])
    (by decide +kernel) stops_140789
private theorem stops_11037 : ReachesStop 11037 :=
  certifiedStep 11037 130849 [(3, 1), (13, 1), (283, 1)]
    (by decide +kernel) (by simp [prime_3, prime_13, prime_283])
    (by decide +kernel) stops_130849
private theorem stops_11019 : ReachesStop 11019 :=
  certifiedStep 11019 303673 [(3, 1), (3673, 1)]
    (by decide +kernel) (by simp [prime_3, prime_3673])
    (by decide +kernel) stops_303673
private theorem stops_7608 : ReachesStop 7608 :=
  certifiedStep 7608 80951 [(2, 3), (3, 1), (317, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_317])
    (by decide +kernel) stops_80951
private theorem stops_7087 : ReachesStop 7087 :=
  certifiedStep 7087 190373 [(19, 1), (373, 1)]
    (by decide +kernel) (by simp [prime_19, prime_373])
    (by decide +kernel) stops_190373
private theorem stops_5108 : ReachesStop 5108 :=
  certifiedStep 5108 127704 [(2, 2), (1277, 1)]
    (by decide +kernel) (by simp [prime_2, prime_1277])
    (by decide +kernel) stops_127704
private theorem stops_5061 : ReachesStop 5061 :=
  certifiedStep 5061 70723 [(3, 1), (7, 1), (241, 1)]
    (by decide +kernel) (by simp [prime_3, prime_7, prime_241])
    (by decide +kernel) stops_70723
private theorem stops_4509 : ReachesStop 4509 :=
  certifiedStep 4509 167027 [(3, 3), (167, 1)]
    (by decide +kernel) (by simp [prime_3, prime_167])
    (by decide +kernel) stops_167027
private theorem stops_4105 : ReachesStop 4105 :=
  certifiedStep 4105 50821 [(5, 1), (821, 1)]
    (by decide +kernel) (by simp [prime_5, prime_821])
    (by decide +kernel) stops_50821
private theorem stops_4077 : ReachesStop 4077 :=
  certifiedStep 4077 45309 [(3, 3), (151, 1)]
    (by decide +kernel) (by simp [prime_3, prime_151])
    (by decide +kernel) stops_45309
private theorem stops_2608 : ReachesStop 2608 :=
  certifiedStep 2608 32608 [(2, 4), (163, 1)]
    (by decide +kernel) (by simp [prime_2, prime_163])
    (by decide +kernel) stops_32608
private theorem stops_2504 : ReachesStop 2504 :=
  certifiedStep 2504 31308 [(2, 3), (313, 1)]
    (by decide +kernel) (by simp [prime_2, prime_313])
    (by decide +kernel) stops_31308
private theorem stops_2309 : ReachesStop 2309 :=
  certifiedStop 2309 [(2309, 1)]
    (by decide +kernel) (by simp [prime_2309])
    (by decide +kernel)
private theorem stops_2053 : ReachesStop 2053 :=
  certifiedStop 2053 [(2053, 1)]
    (by decide +kernel) (by simp [prime_2053])
    (by decide +kernel)
private theorem stops_2025 : ReachesStop 2025 :=
  certifiedStep 2025 22509 [(3, 4), (5, 2)]
    (by decide +kernel) (by simp [prime_3, prime_5])
    (by decide +kernel) stops_22509
private theorem stops_1706 : ReachesStop 1706 :=
  certifiedStep 1706 20853 [(2, 1), (853, 1)]
    (by decide +kernel) (by simp [prime_2, prime_853])
    (by decide +kernel) stops_20853
private theorem stops_1605 : ReachesStop 1605 :=
  certifiedStep 1605 30535 [(3, 1), (5, 1), (107, 1)]
    (by decide +kernel) (by simp [prime_3, prime_5, prime_107])
    (by decide +kernel) stops_30535
private theorem stops_1507 : ReachesStop 1507 :=
  certifiedStep 1507 110137 [(11, 1), (137, 1)]
    (by decide +kernel) (by simp [prime_11, prime_137])
    (by decide +kernel) stops_110137
private theorem stops_1506 : ReachesStop 1506 :=
  certifiedStep 1506 20753 [(2, 1), (3, 1), (251, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_251])
    (by decide +kernel) stops_20753
private theorem stops_1405 : ReachesStop 1405 :=
  certifiedStep 1405 28105 [(5, 1), (281, 1)]
    (by decide +kernel) (by simp [prime_5, prime_281])
    (by decide +kernel) stops_28105
private theorem stops_1308 : ReachesStop 1308 :=
  certifiedStep 1308 20654 [(2, 2), (3, 1), (109, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_109])
    (by decide +kernel) stops_20654
private theorem stops_1209 : ReachesStop 1209 :=
  certifiedStep 1209 13093 [(3, 1), (13, 1), (31, 1)]
    (by decide +kernel) (by simp [prime_3, prime_13, prime_31])
    (by decide +kernel) stops_13093
private theorem stops_1205 : ReachesStop 1205 :=
  certifiedStep 1205 24105 [(5, 1), (241, 1)]
    (by decide +kernel) (by simp [prime_5, prime_241])
    (by decide +kernel) stops_24105
private theorem stops_1099 : ReachesStop 1099 :=
  certifiedStep 1099 15707 [(7, 1), (157, 1)]
    (by decide +kernel) (by simp [prime_7, prime_157])
    (by decide +kernel) stops_15707
private theorem stops_1098 : ReachesStop 1098 :=
  certifiedStep 1098 12209 [(2, 1), (3, 2), (61, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_61])
    (by decide +kernel) stops_12209
private theorem stops_1097 : ReachesStop 1097 :=
  certifiedStop 1097 [(1097, 1)]
    (by decide +kernel) (by simp [prime_1097])
    (by decide +kernel)
private theorem stops_1096 : ReachesStop 1096 :=
  certifiedStep 1096 13708 [(2, 3), (137, 1)]
    (by decide +kernel) (by simp [prime_2, prime_137])
    (by decide +kernel) stops_13708
private theorem stops_1095 : ReachesStop 1095 :=
  certifiedStep 1095 15073 [(3, 1), (5, 1), (73, 1)]
    (by decide +kernel) (by simp [prime_3, prime_5, prime_73])
    (by decide +kernel) stops_15073
private theorem stops_1094 : ReachesStop 1094 :=
  certifiedStep 1094 20547 [(2, 1), (547, 1)]
    (by decide +kernel) (by simp [prime_2, prime_547])
    (by decide +kernel) stops_20547
private theorem stops_1093 : ReachesStop 1093 :=
  certifiedStop 1093 [(1093, 1)]
    (by decide +kernel) (by simp [prime_1093])
    (by decide +kernel)
private theorem stops_1092 : ReachesStop 1092 :=
  certifiedStep 1092 12091 [(2, 2), (3, 1), (7, 1), (13, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_7, prime_13])
    (by decide +kernel) stops_12091
private theorem stops_1091 : ReachesStop 1091 :=
  certifiedStop 1091 [(1091, 1)]
    (by decide +kernel) (by simp [prime_1091])
    (by decide +kernel)
private theorem stops_1089 : ReachesStop 1089 :=
  certifiedStep 1089 11099 [(3, 2), (11, 2)]
    (by decide +kernel) (by simp [prime_3, prime_11])
    (by decide +kernel) stops_11099
private theorem stops_1088 : ReachesStop 1088 :=
  certifiedStep 1088 13608 [(2, 6), (17, 1)]
    (by decide +kernel) (by simp [prime_2, prime_17])
    (by decide +kernel) stops_13608
private theorem stops_1087 : ReachesStop 1087 :=
  certifiedStop 1087 [(1087, 1)]
    (by decide +kernel) (by simp [prime_1087])
    (by decide +kernel)
private theorem stops_1086 : ReachesStop 1086 :=
  certifiedStep 1086 18106 [(2, 1), (3, 1), (181, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_181])
    (by decide +kernel) stops_18106
private theorem stops_1085 : ReachesStop 1085 :=
  certifiedStep 1085 15507 [(5, 1), (7, 1), (31, 1)]
    (by decide +kernel) (by simp [prime_5, prime_7, prime_31])
    (by decide +kernel) stops_15507
private theorem stops_1084 : ReachesStop 1084 :=
  certifiedStep 1084 20542 [(2, 2), (271, 1)]
    (by decide +kernel) (by simp [prime_2, prime_271])
    (by decide +kernel) stops_20542
private theorem stops_1083 : ReachesStop 1083 :=
  certifiedStep 1083 19057 [(3, 1), (19, 2)]
    (by decide +kernel) (by simp [prime_3, prime_19])
    (by decide +kernel) stops_19057
private theorem stops_1082 : ReachesStop 1082 :=
  certifiedStep 1082 20541 [(2, 1), (541, 1)]
    (by decide +kernel) (by simp [prime_2, prime_541])
    (by decide +kernel) stops_20541
private theorem stops_1079 : ReachesStop 1079 :=
  certifiedStep 1079 13083 [(13, 1), (83, 1)]
    (by decide +kernel) (by simp [prime_13, prime_83])
    (by decide +kernel) stops_13083
private theorem stops_1078 : ReachesStop 1078 :=
  certifiedStep 1078 11098 [(2, 1), (7, 2), (11, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_11])
    (by decide +kernel) stops_11098
private theorem stops_1077 : ReachesStop 1077 :=
  certifiedStep 1077 30359 [(3, 1), (359, 1)]
    (by decide +kernel) (by simp [prime_3, prime_359])
    (by decide +kernel) stops_30359
private theorem stops_1076 : ReachesStop 1076 :=
  certifiedStep 1076 20538 [(2, 2), (269, 1)]
    (by decide +kernel) (by simp [prime_2, prime_269])
    (by decide +kernel) stops_20538
private theorem stops_1075 : ReachesStop 1075 :=
  certifiedStep 1075 21505 [(5, 2), (43, 1)]
    (by decide +kernel) (by simp [prime_5, prime_43])
    (by decide +kernel) stops_21505
private theorem stops_1074 : ReachesStop 1074 :=
  certifiedStep 1074 17906 [(2, 1), (3, 1), (179, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_179])
    (by decide +kernel) stops_17906
private theorem stops_1073 : ReachesStop 1073 :=
  certifiedStep 1073 29037 [(29, 1), (37, 1)]
    (by decide +kernel) (by simp [prime_29, prime_37])
    (by decide +kernel) stops_29037
private theorem stops_1071 : ReachesStop 1071 :=
  certifiedStep 1071 11909 [(3, 2), (7, 1), (17, 1)]
    (by decide +kernel) (by simp [prime_3, prime_7, prime_17])
    (by decide +kernel) stops_11909
private theorem stops_1069 : ReachesStop 1069 :=
  certifiedStop 1069 [(1069, 1)]
    (by decide +kernel) (by simp [prime_1069])
    (by decide +kernel)
private theorem stops_1068 : ReachesStop 1068 :=
  certifiedStep 1068 12089 [(2, 2), (3, 1), (89, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_89])
    (by decide +kernel) stops_12089
private theorem stops_1067 : ReachesStop 1067 :=
  certifiedStep 1067 11097 [(11, 1), (97, 1)]
    (by decide +kernel) (by simp [prime_11, prime_97])
    (by decide +kernel) stops_11097
private theorem stops_1066 : ReachesStop 1066 :=
  certifiedStep 1066 13082 [(2, 1), (13, 1), (41, 1)]
    (by decide +kernel) (by simp [prime_2, prime_13, prime_41])
    (by decide +kernel) stops_13082
private theorem stops_1065 : ReachesStop 1065 :=
  certifiedStep 1065 15071 [(3, 1), (5, 1), (71, 1)]
    (by decide +kernel) (by simp [prime_3, prime_5, prime_71])
    (by decide +kernel) stops_15071
private theorem stops_1062 : ReachesStop 1062 :=
  certifiedStep 1062 11809 [(2, 1), (3, 2), (59, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_59])
    (by decide +kernel) stops_11809
private theorem stops_1061 : ReachesStop 1061 :=
  certifiedStop 1061 [(1061, 1)]
    (by decide +kernel) (by simp [prime_1061])
    (by decide +kernel)
private theorem stops_1059 : ReachesStop 1059 :=
  certifiedStep 1059 30353 [(3, 1), (353, 1)]
    (by decide +kernel) (by simp [prime_3, prime_353])
    (by decide +kernel) stops_30353
private theorem stops_1058 : ReachesStop 1058 :=
  certifiedStep 1058 20529 [(2, 1), (23, 2)]
    (by decide +kernel) (by simp [prime_2, prime_23])
    (by decide +kernel) stops_20529
private theorem stops_1057 : ReachesStop 1057 :=
  certifiedStep 1057 15107 [(7, 1), (151, 1)]
    (by decide +kernel) (by simp [prime_7, prime_151])
    (by decide +kernel) stops_15107
private theorem stops_1055 : ReachesStop 1055 :=
  certifiedStep 1055 21105 [(5, 1), (211, 1)]
    (by decide +kernel) (by simp [prime_5, prime_211])
    (by decide +kernel) stops_21105
private theorem stops_1053 : ReachesStop 1053 :=
  certifiedStep 1053 11709 [(3, 4), (13, 1)]
    (by decide +kernel) (by simp [prime_3, prime_13])
    (by decide +kernel) stops_11709
private theorem stops_1052 : ReachesStop 1052 :=
  certifiedStep 1052 20526 [(2, 2), (263, 1)]
    (by decide +kernel) (by simp [prime_2, prime_263])
    (by decide +kernel) stops_20526
private theorem stops_1051 : ReachesStop 1051 :=
  certifiedStop 1051 [(1051, 1)]
    (by decide +kernel) (by simp [prime_1051])
    (by decide +kernel)
private theorem stops_1047 : ReachesStop 1047 :=
  certifiedStep 1047 30349 [(3, 1), (349, 1)]
    (by decide +kernel) (by simp [prime_3, prime_349])
    (by decide +kernel) stops_30349
private theorem stops_1046 : ReachesStop 1046 :=
  certifiedStep 1046 20523 [(2, 1), (523, 1)]
    (by decide +kernel) (by simp [prime_2, prime_523])
    (by decide +kernel) stops_20523
private theorem stops_1044 : ReachesStop 1044 :=
  certifiedStep 1044 11609 [(2, 2), (3, 2), (29, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_29])
    (by decide +kernel) stops_11609
private theorem stops_1043 : ReachesStop 1043 :=
  certifiedStep 1043 14907 [(7, 1), (149, 1)]
    (by decide +kernel) (by simp [prime_7, prime_149])
    (by decide +kernel) stops_14907
private theorem stops_1041 : ReachesStop 1041 :=
  certifiedStep 1041 30347 [(3, 1), (347, 1)]
    (by decide +kernel) (by simp [prime_3, prime_347])
    (by decide +kernel) stops_30347
private theorem stops_1039 : ReachesStop 1039 :=
  certifiedStop 1039 [(1039, 1)]
    (by decide +kernel) (by simp [prime_1039])
    (by decide +kernel)
private theorem stops_1038 : ReachesStop 1038 :=
  certifiedStep 1038 17306 [(2, 1), (3, 1), (173, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_173])
    (by decide +kernel) stops_17306
private theorem stops_1037 : ReachesStop 1037 :=
  certifiedStep 1037 17061 [(17, 1), (61, 1)]
    (by decide +kernel) (by simp [prime_17, prime_61])
    (by decide +kernel) stops_17061
private theorem stops_1034 : ReachesStop 1034 :=
  certifiedStep 1034 11094 [(2, 1), (11, 1), (47, 1)]
    (by decide +kernel) (by simp [prime_2, prime_11, prime_47])
    (by decide +kernel) stops_11094
private theorem stops_1033 : ReachesStop 1033 :=
  certifiedStop 1033 [(1033, 1)]
    (by decide +kernel) (by simp [prime_1033])
    (by decide +kernel)
private theorem stops_1031 : ReachesStop 1031 :=
  certifiedStop 1031 [(1031, 1)]
    (by decide +kernel) (by simp [prime_1031])
    (by decide +kernel)
private theorem stops_1029 : ReachesStop 1029 :=
  certifiedStep 1029 14707 [(3, 1), (7, 3)]
    (by decide +kernel) (by simp [prime_3, prime_7])
    (by decide +kernel) stops_14707
private theorem stops_1026 : ReachesStop 1026 :=
  certifiedStep 1026 11409 [(2, 1), (3, 3), (19, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_19])
    (by decide +kernel) stops_11409
private theorem stops_1023 : ReachesStop 1023 :=
  certifiedStep 1023 11093 [(3, 1), (11, 1), (31, 1)]
    (by decide +kernel) (by simp [prime_3, prime_11, prime_31])
    (by decide +kernel) stops_11093
private theorem stops_1022 : ReachesStop 1022 :=
  certifiedStep 1022 14073 [(2, 1), (7, 1), (73, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_73])
    (by decide +kernel) stops_14073
private theorem stops_1019 : ReachesStop 1019 :=
  certifiedStop 1019 [(1019, 1)]
    (by decide +kernel) (by simp [prime_1019])
    (by decide +kernel)
private theorem stops_1017 : ReachesStop 1017 :=
  certifiedStep 1017 11309 [(3, 2), (113, 1)]
    (by decide +kernel) (by simp [prime_3, prime_113])
    (by decide +kernel) stops_11309
private theorem stops_1013 : ReachesStop 1013 :=
  certifiedStop 1013 [(1013, 1)]
    (by decide +kernel) (by simp [prime_1013])
    (by decide +kernel)
private theorem stops_1011 : ReachesStop 1011 :=
  certifiedStep 1011 30337 [(3, 1), (337, 1)]
    (by decide +kernel) (by simp [prime_3, prime_337])
    (by decide +kernel) stops_30337
private theorem stops_909 : ReachesStop 909 :=
  certifiedStop 909 [(3, 2), (101, 1)]
    (by decide +kernel) (by simp [prime_3, prime_101])
    (by decide +kernel)
private theorem stops_809 : ReachesStop 809 :=
  certifiedStop 809 [(809, 1)]
    (by decide +kernel) (by simp [prime_809])
    (by decide +kernel)
private theorem stops_808 : ReachesStop 808 :=
  certifiedStop 808 [(2, 3), (101, 1)]
    (by decide +kernel) (by simp [prime_2, prime_101])
    (by decide +kernel)
private theorem stops_709 : ReachesStop 709 :=
  certifiedStop 709 [(709, 1)]
    (by decide +kernel) (by simp [prime_709])
    (by decide +kernel)
private theorem stops_708 : ReachesStop 708 :=
  certifiedStep 708 11806 [(2, 2), (3, 1), (59, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_59])
    (by decide +kernel) stops_11806
private theorem stops_707 : ReachesStop 707 :=
  certifiedStop 707 [(7, 1), (101, 1)]
    (by decide +kernel) (by simp [prime_7, prime_101])
    (by decide +kernel)
private theorem stops_609 : ReachesStop 609 :=
  certifiedStep 609 7087 [(3, 1), (7, 1), (29, 1)]
    (by decide +kernel) (by simp [prime_3, prime_7, prime_29])
    (by decide +kernel) stops_7087
private theorem stops_608 : ReachesStop 608 :=
  certifiedStep 608 7608 [(2, 5), (19, 1)]
    (by decide +kernel) (by simp [prime_2, prime_19])
    (by decide +kernel) stops_7608
private theorem stops_607 : ReachesStop 607 :=
  certifiedStop 607 [(607, 1)]
    (by decide +kernel) (by simp [prime_607])
    (by decide +kernel)
private theorem stops_509 : ReachesStop 509 :=
  certifiedStop 509 [(509, 1)]
    (by decide +kernel) (by simp [prime_509])
    (by decide +kernel)
private theorem stops_508 : ReachesStop 508 :=
  certifiedStep 508 12704 [(2, 2), (127, 1)]
    (by decide +kernel) (by simp [prime_2, prime_127])
    (by decide +kernel) stops_12704
private theorem stops_507 : ReachesStop 507 :=
  certifiedStep 507 13039 [(3, 1), (13, 2)]
    (by decide +kernel) (by simp [prime_3, prime_13])
    (by decide +kernel) stops_13039
private theorem stops_506 : ReachesStop 506 :=
  certifiedStep 506 11046 [(2, 1), (11, 1), (23, 1)]
    (by decide +kernel) (by simp [prime_2, prime_11, prime_23])
    (by decide +kernel) stops_11046
private theorem stops_505 : ReachesStop 505 :=
  certifiedStop 505 [(5, 1), (101, 1)]
    (by decide +kernel) (by simp [prime_5, prime_101])
    (by decide +kernel)
private theorem stops_409 : ReachesStop 409 :=
  certifiedStop 409 [(409, 1)]
    (by decide +kernel) (by simp [prime_409])
    (by decide +kernel)
private theorem stops_408 : ReachesStop 408 :=
  certifiedStep 408 5108 [(2, 3), (3, 1), (17, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_17])
    (by decide +kernel) stops_5108
private theorem stops_407 : ReachesStop 407 :=
  certifiedStep 407 11037 [(11, 1), (37, 1)]
    (by decide +kernel) (by simp [prime_11, prime_37])
    (by decide +kernel) stops_11037
private theorem stops_405 : ReachesStop 405 :=
  certifiedStep 405 4509 [(3, 4), (5, 1)]
    (by decide +kernel) (by simp [prime_3, prime_5])
    (by decide +kernel) stops_4509
private theorem stops_309 : ReachesStop 309 :=
  certifiedStop 309 [(3, 1), (103, 1)]
    (by decide +kernel) (by simp [prime_3, prime_103])
    (by decide +kernel)
private theorem stops_308 : ReachesStop 308 :=
  certifiedStep 308 4077 [(2, 2), (7, 1), (11, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7, prime_11])
    (by decide +kernel) stops_4077
private theorem stops_307 : ReachesStop 307 :=
  certifiedStop 307 [(307, 1)]
    (by decide +kernel) (by simp [prime_307])
    (by decide +kernel)
private theorem stops_305 : ReachesStop 305 :=
  certifiedStep 305 5061 [(5, 1), (61, 1)]
    (by decide +kernel) (by simp [prime_5, prime_61])
    (by decide +kernel) stops_5061
private theorem stops_209 : ReachesStop 209 :=
  certifiedStep 209 11019 [(11, 1), (19, 1)]
    (by decide +kernel) (by simp [prime_11, prime_19])
    (by decide +kernel) stops_11019
private theorem stops_208 : ReachesStop 208 :=
  certifiedStep 208 2608 [(2, 4), (13, 1)]
    (by decide +kernel) (by simp [prime_2, prime_13])
    (by decide +kernel) stops_2608
private theorem stops_207 : ReachesStop 207 :=
  certifiedStep 207 2309 [(3, 2), (23, 1)]
    (by decide +kernel) (by simp [prime_3, prime_23])
    (by decide +kernel) stops_2309
private theorem stops_206 : ReachesStop 206 :=
  certifiedStop 206 [(2, 1), (103, 1)]
    (by decide +kernel) (by simp [prime_2, prime_103])
    (by decide +kernel)
private theorem stops_205 : ReachesStop 205 :=
  certifiedStep 205 4105 [(5, 1), (41, 1)]
    (by decide +kernel) (by simp [prime_5, prime_41])
    (by decide +kernel) stops_4105
private theorem stops_109 : ReachesStop 109 :=
  certifiedStop 109 [(109, 1)]
    (by decide +kernel) (by simp [prime_109])
    (by decide +kernel)
private theorem stops_108 : ReachesStop 108 :=
  certifiedStep 108 1209 [(2, 2), (3, 3)]
    (by decide +kernel) (by simp [prime_2, prime_3])
    (by decide +kernel) stops_1209
private theorem stops_107 : ReachesStop 107 :=
  certifiedStop 107 [(107, 1)]
    (by decide +kernel) (by simp [prime_107])
    (by decide +kernel)
private theorem stops_106 : ReachesStop 106 :=
  certifiedStep 106 2053 [(2, 1), (53, 1)]
    (by decide +kernel) (by simp [prime_2, prime_53])
    (by decide +kernel) stops_2053
private theorem stops_105 : ReachesStop 105 :=
  certifiedStep 105 1507 [(3, 1), (5, 1), (7, 1)]
    (by decide +kernel) (by simp [prime_3, prime_5, prime_7])
    (by decide +kernel) stops_1507
private theorem stops_104 : ReachesStop 104 :=
  certifiedStep 104 1308 [(2, 3), (13, 1)]
    (by decide +kernel) (by simp [prime_2, prime_13])
    (by decide +kernel) stops_1308
private theorem stops_103 : ReachesStop 103 :=
  certifiedStop 103 [(103, 1)]
    (by decide +kernel) (by simp [prime_103])
    (by decide +kernel)
private theorem stops_102 : ReachesStop 102 :=
  certifiedStep 102 1706 [(2, 1), (3, 1), (17, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_17])
    (by decide +kernel) stops_1706
private theorem stops_101 : ReachesStop 101 :=
  certifiedStop 101 [(101, 1)]
    (by decide +kernel) (by simp [prime_101])
    (by decide +kernel)
private theorem stops_100 : ReachesStop 100 :=
  certifiedStep 100 2504 [(2, 2), (5, 2)]
    (by decide +kernel) (by simp [prime_2, prime_5])
    (by decide +kernel) stops_2504
private theorem stops_99 : ReachesStop 99 :=
  certifiedStep 99 1099 [(3, 2), (11, 1)]
    (by decide +kernel) (by simp [prime_3, prime_11])
    (by decide +kernel) stops_1099
private theorem stops_98 : ReachesStop 98 :=
  certifiedStep 98 1098 [(2, 1), (7, 2)]
    (by decide +kernel) (by simp [prime_2, prime_7])
    (by decide +kernel) stops_1098
private theorem stops_97 : ReachesStop 97 :=
  certifiedStep 97 1097 [(97, 1)]
    (by decide +kernel) (by simp [prime_97])
    (by decide +kernel) stops_1097
private theorem stops_96 : ReachesStop 96 :=
  certifiedStep 96 1096 [(2, 5), (3, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3])
    (by decide +kernel) stops_1096
private theorem stops_95 : ReachesStop 95 :=
  certifiedStep 95 1095 [(5, 1), (19, 1)]
    (by decide +kernel) (by simp [prime_5, prime_19])
    (by decide +kernel) stops_1095
private theorem stops_94 : ReachesStop 94 :=
  certifiedStep 94 1094 [(2, 1), (47, 1)]
    (by decide +kernel) (by simp [prime_2, prime_47])
    (by decide +kernel) stops_1094
private theorem stops_93 : ReachesStop 93 :=
  certifiedStep 93 1093 [(3, 1), (31, 1)]
    (by decide +kernel) (by simp [prime_3, prime_31])
    (by decide +kernel) stops_1093
private theorem stops_92 : ReachesStop 92 :=
  certifiedStep 92 1092 [(2, 2), (23, 1)]
    (by decide +kernel) (by simp [prime_2, prime_23])
    (by decide +kernel) stops_1092
private theorem stops_91 : ReachesStop 91 :=
  certifiedStep 91 1091 [(7, 1), (13, 1)]
    (by decide +kernel) (by simp [prime_7, prime_13])
    (by decide +kernel) stops_1091
private theorem stops_90 : ReachesStop 90 :=
  certifiedStep 90 1506 [(2, 1), (3, 2), (5, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5])
    (by decide +kernel) stops_1506
private theorem stops_89 : ReachesStop 89 :=
  certifiedStep 89 1089 [(89, 1)]
    (by decide +kernel) (by simp [prime_89])
    (by decide +kernel) stops_1089
private theorem stops_88 : ReachesStop 88 :=
  certifiedStep 88 1088 [(2, 3), (11, 1)]
    (by decide +kernel) (by simp [prime_2, prime_11])
    (by decide +kernel) stops_1088
private theorem stops_87 : ReachesStop 87 :=
  certifiedStep 87 1087 [(3, 1), (29, 1)]
    (by decide +kernel) (by simp [prime_3, prime_29])
    (by decide +kernel) stops_1087
private theorem stops_86 : ReachesStop 86 :=
  certifiedStep 86 1086 [(2, 1), (43, 1)]
    (by decide +kernel) (by simp [prime_2, prime_43])
    (by decide +kernel) stops_1086
private theorem stops_85 : ReachesStop 85 :=
  certifiedStep 85 1085 [(5, 1), (17, 1)]
    (by decide +kernel) (by simp [prime_5, prime_17])
    (by decide +kernel) stops_1085
private theorem stops_84 : ReachesStop 84 :=
  certifiedStep 84 1084 [(2, 2), (3, 1), (7, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_7])
    (by decide +kernel) stops_1084
private theorem stops_83 : ReachesStop 83 :=
  certifiedStep 83 1083 [(83, 1)]
    (by decide +kernel) (by simp [prime_83])
    (by decide +kernel) stops_1083
private theorem stops_82 : ReachesStop 82 :=
  certifiedStep 82 1082 [(2, 1), (41, 1)]
    (by decide +kernel) (by simp [prime_2, prime_41])
    (by decide +kernel) stops_1082
private theorem stops_81 : ReachesStop 81 :=
  certifiedStep 81 909 [(3, 4)]
    (by decide +kernel) (by simp [prime_3])
    (by decide +kernel) stops_909
private theorem stops_80 : ReachesStop 80 :=
  certifiedStep 80 1605 [(2, 4), (5, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5])
    (by decide +kernel) stops_1605
private theorem stops_79 : ReachesStop 79 :=
  certifiedStep 79 1079 [(79, 1)]
    (by decide +kernel) (by simp [prime_79])
    (by decide +kernel) stops_1079
private theorem stops_78 : ReachesStop 78 :=
  certifiedStep 78 1078 [(2, 1), (3, 1), (13, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_13])
    (by decide +kernel) stops_1078
private theorem stops_77 : ReachesStop 77 :=
  certifiedStep 77 1077 [(7, 1), (11, 1)]
    (by decide +kernel) (by simp [prime_7, prime_11])
    (by decide +kernel) stops_1077
private theorem stops_76 : ReachesStop 76 :=
  certifiedStep 76 1076 [(2, 2), (19, 1)]
    (by decide +kernel) (by simp [prime_2, prime_19])
    (by decide +kernel) stops_1076
private theorem stops_75 : ReachesStop 75 :=
  certifiedStep 75 1075 [(3, 1), (5, 2)]
    (by decide +kernel) (by simp [prime_3, prime_5])
    (by decide +kernel) stops_1075
private theorem stops_74 : ReachesStop 74 :=
  certifiedStep 74 1074 [(2, 1), (37, 1)]
    (by decide +kernel) (by simp [prime_2, prime_37])
    (by decide +kernel) stops_1074
private theorem stops_73 : ReachesStop 73 :=
  certifiedStep 73 1073 [(73, 1)]
    (by decide +kernel) (by simp [prime_73])
    (by decide +kernel) stops_1073
private theorem stops_72 : ReachesStop 72 :=
  certifiedStep 72 809 [(2, 3), (3, 2)]
    (by decide +kernel) (by simp [prime_2, prime_3])
    (by decide +kernel) stops_809
private theorem stops_71 : ReachesStop 71 :=
  certifiedStep 71 1071 [(71, 1)]
    (by decide +kernel) (by simp [prime_71])
    (by decide +kernel) stops_1071
private theorem stops_70 : ReachesStop 70 :=
  certifiedStep 70 1405 [(2, 1), (5, 1), (7, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5, prime_7])
    (by decide +kernel) stops_1405
private theorem stops_69 : ReachesStop 69 :=
  certifiedStep 69 1069 [(3, 1), (23, 1)]
    (by decide +kernel) (by simp [prime_3, prime_23])
    (by decide +kernel) stops_1069
private theorem stops_68 : ReachesStop 68 :=
  certifiedStep 68 1068 [(2, 2), (17, 1)]
    (by decide +kernel) (by simp [prime_2, prime_17])
    (by decide +kernel) stops_1068
private theorem stops_67 : ReachesStop 67 :=
  certifiedStep 67 1067 [(67, 1)]
    (by decide +kernel) (by simp [prime_67])
    (by decide +kernel) stops_1067
private theorem stops_66 : ReachesStop 66 :=
  certifiedStep 66 1066 [(2, 1), (3, 1), (11, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_11])
    (by decide +kernel) stops_1066
private theorem stops_65 : ReachesStop 65 :=
  certifiedStep 65 1065 [(5, 1), (13, 1)]
    (by decide +kernel) (by simp [prime_5, prime_13])
    (by decide +kernel) stops_1065
private theorem stops_64 : ReachesStop 64 :=
  certifiedStep 64 808 [(2, 6)]
    (by decide +kernel) (by simp [prime_2])
    (by decide +kernel) stops_808
private theorem stops_63 : ReachesStop 63 :=
  certifiedStep 63 709 [(3, 2), (7, 1)]
    (by decide +kernel) (by simp [prime_3, prime_7])
    (by decide +kernel) stops_709
private theorem stops_62 : ReachesStop 62 :=
  certifiedStep 62 1062 [(2, 1), (31, 1)]
    (by decide +kernel) (by simp [prime_2, prime_31])
    (by decide +kernel) stops_1062
private theorem stops_61 : ReachesStop 61 :=
  certifiedStep 61 1061 [(61, 1)]
    (by decide +kernel) (by simp [prime_61])
    (by decide +kernel) stops_1061
private theorem stops_60 : ReachesStop 60 :=
  certifiedStep 60 1205 [(2, 2), (3, 1), (5, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5])
    (by decide +kernel) stops_1205
private theorem stops_59 : ReachesStop 59 :=
  certifiedStep 59 1059 [(59, 1)]
    (by decide +kernel) (by simp [prime_59])
    (by decide +kernel) stops_1059
private theorem stops_58 : ReachesStop 58 :=
  certifiedStep 58 1058 [(2, 1), (29, 1)]
    (by decide +kernel) (by simp [prime_2, prime_29])
    (by decide +kernel) stops_1058
private theorem stops_57 : ReachesStop 57 :=
  certifiedStep 57 1057 [(3, 1), (19, 1)]
    (by decide +kernel) (by simp [prime_3, prime_19])
    (by decide +kernel) stops_1057
private theorem stops_56 : ReachesStop 56 :=
  certifiedStep 56 708 [(2, 3), (7, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7])
    (by decide +kernel) stops_708
private theorem stops_55 : ReachesStop 55 :=
  certifiedStep 55 1055 [(5, 1), (11, 1)]
    (by decide +kernel) (by simp [prime_5, prime_11])
    (by decide +kernel) stops_1055
private theorem stops_54 : ReachesStop 54 :=
  certifiedStep 54 609 [(2, 1), (3, 3)]
    (by decide +kernel) (by simp [prime_2, prime_3])
    (by decide +kernel) stops_609
private theorem stops_53 : ReachesStop 53 :=
  certifiedStep 53 1053 [(53, 1)]
    (by decide +kernel) (by simp [prime_53])
    (by decide +kernel) stops_1053
private theorem stops_52 : ReachesStop 52 :=
  certifiedStep 52 1052 [(2, 2), (13, 1)]
    (by decide +kernel) (by simp [prime_2, prime_13])
    (by decide +kernel) stops_1052
private theorem stops_51 : ReachesStop 51 :=
  certifiedStep 51 1051 [(3, 1), (17, 1)]
    (by decide +kernel) (by simp [prime_3, prime_17])
    (by decide +kernel) stops_1051
private theorem stops_50 : ReachesStop 50 :=
  certifiedStep 50 2025 [(2, 1), (5, 2)]
    (by decide +kernel) (by simp [prime_2, prime_5])
    (by decide +kernel) stops_2025
private theorem stops_49 : ReachesStop 49 :=
  certifiedStep 49 707 [(7, 2)]
    (by decide +kernel) (by simp [prime_7])
    (by decide +kernel) stops_707
private theorem stops_48 : ReachesStop 48 :=
  certifiedStep 48 608 [(2, 4), (3, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3])
    (by decide +kernel) stops_608
private theorem stops_47 : ReachesStop 47 :=
  certifiedStep 47 1047 [(47, 1)]
    (by decide +kernel) (by simp [prime_47])
    (by decide +kernel) stops_1047
private theorem stops_46 : ReachesStop 46 :=
  certifiedStep 46 1046 [(2, 1), (23, 1)]
    (by decide +kernel) (by simp [prime_2, prime_23])
    (by decide +kernel) stops_1046
private theorem stops_45 : ReachesStop 45 :=
  certifiedStep 45 509 [(3, 2), (5, 1)]
    (by decide +kernel) (by simp [prime_3, prime_5])
    (by decide +kernel) stops_509
private theorem stops_44 : ReachesStop 44 :=
  certifiedStep 44 1044 [(2, 2), (11, 1)]
    (by decide +kernel) (by simp [prime_2, prime_11])
    (by decide +kernel) stops_1044
private theorem stops_43 : ReachesStop 43 :=
  certifiedStep 43 1043 [(43, 1)]
    (by decide +kernel) (by simp [prime_43])
    (by decide +kernel) stops_1043
private theorem stops_42 : ReachesStop 42 :=
  certifiedStep 42 607 [(2, 1), (3, 1), (7, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_7])
    (by decide +kernel) stops_607
private theorem stops_41 : ReachesStop 41 :=
  certifiedStep 41 1041 [(41, 1)]
    (by decide +kernel) (by simp [prime_41])
    (by decide +kernel) stops_1041
private theorem stops_40 : ReachesStop 40 :=
  certifiedStep 40 508 [(2, 3), (5, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5])
    (by decide +kernel) stops_508
private theorem stops_39 : ReachesStop 39 :=
  certifiedStep 39 1039 [(3, 1), (13, 1)]
    (by decide +kernel) (by simp [prime_3, prime_13])
    (by decide +kernel) stops_1039
private theorem stops_38 : ReachesStop 38 :=
  certifiedStep 38 1038 [(2, 1), (19, 1)]
    (by decide +kernel) (by simp [prime_2, prime_19])
    (by decide +kernel) stops_1038
private theorem stops_37 : ReachesStop 37 :=
  certifiedStep 37 1037 [(37, 1)]
    (by decide +kernel) (by simp [prime_37])
    (by decide +kernel) stops_1037
private theorem stops_36 : ReachesStop 36 :=
  certifiedStep 36 409 [(2, 2), (3, 2)]
    (by decide +kernel) (by simp [prime_2, prime_3])
    (by decide +kernel) stops_409
private theorem stops_35 : ReachesStop 35 :=
  certifiedStep 35 507 [(5, 1), (7, 1)]
    (by decide +kernel) (by simp [prime_5, prime_7])
    (by decide +kernel) stops_507
private theorem stops_34 : ReachesStop 34 :=
  certifiedStep 34 1034 [(2, 1), (17, 1)]
    (by decide +kernel) (by simp [prime_2, prime_17])
    (by decide +kernel) stops_1034
private theorem stops_33 : ReachesStop 33 :=
  certifiedStep 33 1033 [(3, 1), (11, 1)]
    (by decide +kernel) (by simp [prime_3, prime_11])
    (by decide +kernel) stops_1033
private theorem stops_32 : ReachesStop 32 :=
  certifiedStep 32 408 [(2, 5)]
    (by decide +kernel) (by simp [prime_2])
    (by decide +kernel) stops_408
private theorem stops_31 : ReachesStop 31 :=
  certifiedStep 31 1031 [(31, 1)]
    (by decide +kernel) (by simp [prime_31])
    (by decide +kernel) stops_1031
private theorem stops_30 : ReachesStop 30 :=
  certifiedStep 30 506 [(2, 1), (3, 1), (5, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3, prime_5])
    (by decide +kernel) stops_506
private theorem stops_29 : ReachesStop 29 :=
  certifiedStep 29 1029 [(29, 1)]
    (by decide +kernel) (by simp [prime_29])
    (by decide +kernel) stops_1029
private theorem stops_28 : ReachesStop 28 :=
  certifiedStep 28 407 [(2, 2), (7, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7])
    (by decide +kernel) stops_407
private theorem stops_27 : ReachesStop 27 :=
  certifiedStep 27 309 [(3, 3)]
    (by decide +kernel) (by simp [prime_3])
    (by decide +kernel) stops_309
private theorem stops_26 : ReachesStop 26 :=
  certifiedStep 26 1026 [(2, 1), (13, 1)]
    (by decide +kernel) (by simp [prime_2, prime_13])
    (by decide +kernel) stops_1026
private theorem stops_25 : ReachesStop 25 :=
  certifiedStep 25 505 [(5, 2)]
    (by decide +kernel) (by simp [prime_5])
    (by decide +kernel) stops_505
private theorem stops_24 : ReachesStop 24 :=
  certifiedStep 24 308 [(2, 3), (3, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3])
    (by decide +kernel) stops_308
private theorem stops_23 : ReachesStop 23 :=
  certifiedStep 23 1023 [(23, 1)]
    (by decide +kernel) (by simp [prime_23])
    (by decide +kernel) stops_1023
private theorem stops_22 : ReachesStop 22 :=
  certifiedStep 22 1022 [(2, 1), (11, 1)]
    (by decide +kernel) (by simp [prime_2, prime_11])
    (by decide +kernel) stops_1022
private theorem stops_21 : ReachesStop 21 :=
  certifiedStep 21 307 [(3, 1), (7, 1)]
    (by decide +kernel) (by simp [prime_3, prime_7])
    (by decide +kernel) stops_307
private theorem stops_20 : ReachesStop 20 :=
  certifiedStep 20 405 [(2, 2), (5, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5])
    (by decide +kernel) stops_405
private theorem stops_19 : ReachesStop 19 :=
  certifiedStep 19 1019 [(19, 1)]
    (by decide +kernel) (by simp [prime_19])
    (by decide +kernel) stops_1019
private theorem stops_18 : ReachesStop 18 :=
  certifiedStep 18 209 [(2, 1), (3, 2)]
    (by decide +kernel) (by simp [prime_2, prime_3])
    (by decide +kernel) stops_209
private theorem stops_17 : ReachesStop 17 :=
  certifiedStep 17 1017 [(17, 1)]
    (by decide +kernel) (by simp [prime_17])
    (by decide +kernel) stops_1017
private theorem stops_16 : ReachesStop 16 :=
  certifiedStep 16 208 [(2, 4)]
    (by decide +kernel) (by simp [prime_2])
    (by decide +kernel) stops_208
private theorem stops_15 : ReachesStop 15 :=
  certifiedStep 15 305 [(3, 1), (5, 1)]
    (by decide +kernel) (by simp [prime_3, prime_5])
    (by decide +kernel) stops_305
private theorem stops_14 : ReachesStop 14 :=
  certifiedStep 14 207 [(2, 1), (7, 1)]
    (by decide +kernel) (by simp [prime_2, prime_7])
    (by decide +kernel) stops_207
private theorem stops_13 : ReachesStop 13 :=
  certifiedStep 13 1013 [(13, 1)]
    (by decide +kernel) (by simp [prime_13])
    (by decide +kernel) stops_1013
private theorem stops_12 : ReachesStop 12 :=
  certifiedStep 12 206 [(2, 2), (3, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3])
    (by decide +kernel) stops_206
private theorem stops_11 : ReachesStop 11 :=
  certifiedStep 11 1011 [(11, 1)]
    (by decide +kernel) (by simp [prime_11])
    (by decide +kernel) stops_1011
private theorem stops_10 : ReachesStop 10 :=
  certifiedStep 10 205 [(2, 1), (5, 1)]
    (by decide +kernel) (by simp [prime_2, prime_5])
    (by decide +kernel) stops_205
private theorem stops_9 : ReachesStop 9 :=
  certifiedStep 9 109 [(3, 2)]
    (by decide +kernel) (by simp [prime_3])
    (by decide +kernel) stops_109
private theorem stops_8 : ReachesStop 8 :=
  certifiedStep 8 108 [(2, 3)]
    (by decide +kernel) (by simp [prime_2])
    (by decide +kernel) stops_108
private theorem stops_7 : ReachesStop 7 :=
  certifiedStep 7 107 [(7, 1)]
    (by decide +kernel) (by simp [prime_7])
    (by decide +kernel) stops_107
private theorem stops_6 : ReachesStop 6 :=
  certifiedStep 6 106 [(2, 1), (3, 1)]
    (by decide +kernel) (by simp [prime_2, prime_3])
    (by decide +kernel) stops_106
private theorem stops_5 : ReachesStop 5 :=
  certifiedStep 5 105 [(5, 1)]
    (by decide +kernel) (by simp [prime_5])
    (by decide +kernel) stops_105
private theorem stops_4 : ReachesStop 4 :=
  certifiedStep 4 104 [(2, 2)]
    (by decide +kernel) (by simp [prime_2])
    (by decide +kernel) stops_104
private theorem stops_3 : ReachesStop 3 :=
  certifiedStep 3 103 [(3, 1)]
    (by decide +kernel) (by simp [prime_3])
    (by decide +kernel) stops_103
private theorem stops_2 : ReachesStop 2 :=
  certifiedStep 2 102 [(2, 1)]
    (by decide +kernel) (by simp [prime_2])
    (by decide +kernel) stops_102
private theorem stops_1 : ReachesStop 1 :=
  certifiedStep 1 101 []
    (by decide +kernel) (by simp)
    (by decide +kernel) stops_101

theorem OMA.solution : OMA.R_oeis_a365994_R1.H1 := by
  intro n hn hn'
  interval_cases n
  · exact stops_1
  · exact stops_2
  · exact stops_3
  · exact stops_4
  · exact stops_5
  · exact stops_6
  · exact stops_7
  · exact stops_8
  · exact stops_9
  · exact stops_10
  · exact stops_11
  · exact stops_12
  · exact stops_13
  · exact stops_14
  · exact stops_15
  · exact stops_16
  · exact stops_17
  · exact stops_18
  · exact stops_19
  · exact stops_20
  · exact stops_21
  · exact stops_22
  · exact stops_23
  · exact stops_24
  · exact stops_25
  · exact stops_26
  · exact stops_27
  · exact stops_28
  · exact stops_29
  · exact stops_30
  · exact stops_31
  · exact stops_32
  · exact stops_33
  · exact stops_34
  · exact stops_35
  · exact stops_36
  · exact stops_37
  · exact stops_38
  · exact stops_39
  · exact stops_40
  · exact stops_41
  · exact stops_42
  · exact stops_43
  · exact stops_44
  · exact stops_45
  · exact stops_46
  · exact stops_47
  · exact stops_48
  · exact stops_49
  · exact stops_50
  · exact stops_51
  · exact stops_52
  · exact stops_53
  · exact stops_54
  · exact stops_55
  · exact stops_56
  · exact stops_57
  · exact stops_58
  · exact stops_59
  · exact stops_60
  · exact stops_61
  · exact stops_62
  · exact stops_63
  · exact stops_64
  · exact stops_65
  · exact stops_66
  · exact stops_67
  · exact stops_68
  · exact stops_69
  · exact stops_70
  · exact stops_71
  · exact stops_72
  · exact stops_73
  · exact stops_74
  · exact stops_75
  · exact stops_76
  · exact stops_77
  · exact stops_78
  · exact stops_79
  · exact stops_80
  · exact stops_81
  · exact stops_82
  · exact stops_83
  · exact stops_84
  · exact stops_85
  · exact stops_86
  · exact stops_87
  · exact stops_88
  · exact stops_89
  · exact stops_90
  · exact stops_91
  · exact stops_92
  · exact stops_93
  · exact stops_94
  · exact stops_95
  · exact stops_96
  · exact stops_97
  · exact stops_98
  · exact stops_99
  · exact stops_100

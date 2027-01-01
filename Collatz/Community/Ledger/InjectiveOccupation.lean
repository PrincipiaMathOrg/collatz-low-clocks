import Mathlib
import Collatz.Community.Ledger.ShortWordCollision
import Collatz.Ledger.SignedShortcutClock

/-!
# Occupation bound for injective shortcut orbits (div-repair Theorem T, linger Prop (a))

lean-85 (landed by lean-87): sorry-free, std axioms.

`T = shortcutStep`, `x n = T^[n] x₀`. If `n ↦ x n` is injective (e.g. the orbit is unbounded,
`injective_shortcutIterates_of_hasUnboundedOrbit`), then for all `k`, `A`, `N`:

  `#{n < N : x n < 2^(k+1)} ≤ 2 · ∑_{A < a ≤ k} C(k,a) + ⌈9·3^A/4⌉`.

Split by the weight `a = oddCount k (x n)` of the next `k` parity letters.
* `a > A`: the weight depends only on `x n mod 2^k` (`oddCount_mod`); at most two integers below
  `2^(k+1)` share a residue, and `#{r < 2^k : oddCount k r = a} = C(k,a)` (`AffineOddCount.cnt_eq`).
* `a ≤ A`: `4 · x (n+k) < 9 · 3^A` (from `prefix_signed_bound`), and `n ↦ x (n+k)` is injective.
-/

namespace CollatzConjecture.InjectiveOccupation

open Finset Function CollatzConjecture.SignedPrefixGate

/-- After `k` steps from `y < 2^(k+1)` with `a` odd letters, `4 T^k y < 9 · 3^a`. -/
theorem four_mul_iterate_lt (k y : ℕ) (hy : y < 2 ^ (k + 1)) :
    4 * shortcutStep^[k] y < 9 * 3 ^ oddCount k y := by
  obtain ⟨C, hC, -, hhi⟩ := prefix_signed_bound 1 k y le_rfl
  set z := shortcutStep^[k] y
  set a := oddCount k y
  set P := 2 ^ k with hP
  have hy' : y + 1 ≤ 2 * P := by rw [hP, ← pow_succ']; omega
  have hPpos : 0 < P := by positivity
  rw [one_mul] at hhi
  rcases a with _ | _ | a
  · simp only [pow_zero, mul_one, one_mul] at hC hhi
    by_contra h
    have : 3 * P ≤ P * (z + 1) := by nlinarith
    nlinarith
  · simp only [zero_add, pow_one] at hC hhi
    by_contra h
    have : 7 ≤ z := by omega
    nlinarith
  · set Q := 2 ^ (a + 2)
    set R := 3 ^ (a + 2)
    have hQ : 4 ≤ Q := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ Q := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hR : 0 < R := by positivity
    by_contra h
    push Not at h
    -- 4QP(z+1) = 4QRy + 4QC ≤ 4QR(2P-1) + 4PR ≤ 9QPR < QP(9R+4) ≤ 4QP(z+1)
    have e1 : Q * (P * (z + 1)) = Q * (R * y) + Q * C := by rw [hC]; ring
    have e2 : 4 * (Q * C) ≤ Q * (P * R) := by nlinarith
    have e3 : Q * (R * y) + Q * R ≤ Q * R * (2 * P) := by nlinarith
    have e4 : Q * P * (9 * R + 4) ≤ Q * P * (4 * (z + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have e5 : 0 < Q * P * R := by positivity
    nlinarith

theorem four_mul_iterate_lt_of_le {k y A : ℕ} (hy : y < 2 ^ (k + 1)) (hA : oddCount k y ≤ A) :
    4 * shortcutStep^[k] y < 9 * 3 ^ A :=
  (four_mul_iterate_lt k y hy).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hA))

/-- Residues mod `2^k` of weight exactly `a` number `C(k,a)` (Terras). -/
theorem card_weight_eq (k a : ℕ) :
    #{r ∈ range (2 ^ k) | oddCount k r = a} = k.choose a := by
  rw [← AffineOddCount.cnt_eq k 0 1 a rfl, AffineOddCount.cnt, card_filter]
  simp

/-- Residues mod `2^k` of weight `> A` number `∑_{A < a ≤ k} C(k,a)`. -/
theorem card_weight_gt (k A : ℕ) :
    #{r ∈ range (2 ^ k) | A < oddCount k r} = ∑ a ∈ Ioc A k, k.choose a := by
  rw [card_eq_sum_card_fiberwise (f := fun r => oddCount k r) (t := Ioc A k)]
  · refine sum_congr rfl fun a ha => ?_
    rw [← card_weight_eq k a, filter_filter]
    congr 1
    refine filter_congr fun r _ => ?_
    rw [mem_Ioc] at ha
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ ha.1, h⟩
  · intro r hr
    simp only [coe_filter, Set.mem_ofPred_eq] at hr
    simp only [coe_Ioc, Set.mem_Ioc]
    exact ⟨hr.2, oddCount_le k r⟩

/-- **Occupation bound** (finite form). For an injective shortcut orbit, every `k, A, N`. -/
theorem occupation_bound {x₀ : ℕ} (hinj : Injective (fun n : ℕ => shortcutStep^[n] x₀))
    (k A N : ℕ) :
    #{n ∈ range N | shortcutStep^[n] x₀ < 2 ^ (k + 1)} ≤
      2 * ∑ a ∈ Ioc A k, k.choose a + (9 * 3 ^ A + 3) / 4 := by
  set x : ℕ → ℕ := fun n => shortcutStep^[n] x₀ with hx
  set S := {n ∈ range N | x n < 2 ^ (k + 1)}
  rw [← card_filter_add_card_filter_not (fun n => A < oddCount k (x n)), add_comm, add_comm (2 * ∑ a ∈ Ioc A k, k.choose a)]
  apply add_le_add
  · -- low weight: n ↦ x (n + k) is injective into {y : 4y < 9·3^A}
    calc #{n ∈ S | ¬A < oddCount k (x n)}
        ≤ #(range ((9 * 3 ^ A + 3) / 4)) := by
          apply card_le_card_of_injOn (fun n => x (n + k))
          · intro n hn
            simp only [coe_filter, Set.mem_ofPred_eq, S, mem_filter] at hn
            have h := four_mul_iterate_lt_of_le hn.1.2 (not_lt.mp hn.2)
            simp only [coe_range, Set.mem_Iio]
            have e : x (n + k) = shortcutStep^[k] (x n) := by
              simp only [hx]; rw [add_comm, iterate_add_apply]
            rw [e]; omega
          · intro n _ m _ h
            have := hinj h
            simpa using this
      _ = (9 * 3 ^ A + 3) / 4 := card_range _
  · -- high weight: n ↦ x n % 2^k, fibres of size ≤ 2
    rw [← card_weight_gt]
    apply card_le_mul_card_image_of_maps_to (f := fun n => x n % 2 ^ k)
    · intro n hn
      simp only [mem_filter, S, mem_range] at hn ⊢
      exact ⟨Nat.mod_lt _ (by positivity), by rw [ShortWordCollision.oddCount_mod]; exact hn.2⟩
    · intro r _
      calc #{n ∈ {n ∈ S | A < oddCount k (x n)} | x n % 2 ^ k = r}
          ≤ #({r, r + 2 ^ k} : Finset ℕ) := by
            apply card_le_card_of_injOn x
            · intro n hn
              simp only [coe_filter, Set.mem_ofPred_eq, S, mem_filter] at hn
              have h1 := hn.1.1.2
              have h2 := hn.2
              rw [pow_succ] at h1
              simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
              have := Nat.mod_add_div (x n) (2 ^ k)
              have hq : x n / 2 ^ k < 2 := by
                rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
              interval_cases hq' : x n / 2 ^ k
              · left; omega
              · right; omega
            · intro n _ m _ h
              exact hinj h
        _ ≤ 2 := card_le_two

/-- Same bound for every unbounded orbit, via the landed injectivity. -/
theorem occupation_bound_of_hasUnboundedOrbit {x₀ : ℕ} (h : HasUnboundedOrbit x₀) (k A N : ℕ) :
    #{n ∈ range N | shortcutStep^[n] x₀ < 2 ^ (k + 1)} ≤
      2 * ∑ a ∈ Ioc A k, k.choose a + (9 * 3 ^ A + 3) / 4 :=
  occupation_bound (injective_shortcutIterates_of_hasUnboundedOrbit h) k A N

/-- Infinite form: the set of times below `2^(k+1)` is finite with the same bound. -/
theorem occupation_ncard {x₀ : ℕ} (hinj : Injective (fun n : ℕ => shortcutStep^[n] x₀))
    (k A : ℕ) :
    {n | shortcutStep^[n] x₀ < 2 ^ (k + 1)}.Finite ∧
      {n | shortcutStep^[n] x₀ < 2 ^ (k + 1)}.ncard ≤
        2 * ∑ a ∈ Ioc A k, k.choose a + (9 * 3 ^ A + 3) / 4 := by
  have hfin : {n | shortcutStep^[n] x₀ < 2 ^ (k + 1)}.Finite :=
    (Set.finite_lt_nat (2 ^ (k + 1))).preimage hinj.injOn
  refine ⟨hfin, ?_⟩
  obtain ⟨N, hN⟩ := hfin.bddAbove
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  refine le_trans (card_le_card ?_) (occupation_bound hinj k A (N + 1))
  intro n hn
  rw [Set.Finite.mem_toFinset] at hn
  simp only [mem_filter, mem_range]
  exact ⟨Nat.lt_succ_of_le (hN hn), hn⟩

end CollatzConjecture.InjectiveOccupation

#print axioms CollatzConjecture.InjectiveOccupation.occupation_bound
#print axioms CollatzConjecture.InjectiveOccupation.occupation_ncard
#print axioms CollatzConjecture.InjectiveOccupation.occupation_bound_of_hasUnboundedOrbit

import Mathlib
import Collatz.Community.Ledger.TwoLevelDigitCount

/-!
# Two-level cycles: digit lists with forbidden opposite pairs (part 29, §3, the `7/9` saving)

`C n τ` is the set of digit lists `f : Fin n → {-1,0,1}` with `f t · f (t+1) ≠ -1` whenever
`τ t` holds (`t + 1 < n`): no opposite nonzero digits on a constrained edge. Peeling the list from
the front (`card_C`) gives `|C n τ| ≤ 7^k 3^{n-2k}` with `k = kk n τ` the greedy number of disjoint
constrained pairs (`TwoLevelDigitCount.allowed`, 7 of the 9 pairs). If no two consecutive edges
are constrained, `kk n τ` is the number of constrained edges `t < n - 1` (`kk_eq`).
-/

namespace CollatzConjecture.TwoLevelPairCount

open Finset TwoLevelDigitCount

def C (n : ℕ) (τ : ℕ → Bool) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n => Icc (-1 : ℤ) 1).filter
    (fun f => ∀ t : Fin n, ∀ h : t.val + 1 < n, τ t.val = true → f t * f ⟨t.val + 1, h⟩ ≠ -1)

def kk : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | n + 2, τ => if τ 0 then kk n (fun t => τ (t + 2)) + 1 else kk (n + 1) (fun t => τ (t + 1))

theorem kk_le : ∀ n τ, 2 * kk n τ ≤ n
  | 0, _ => by simp [kk]
  | 1, _ => by simp [kk]
  | n + 2, τ => by
    unfold kk
    split_ifs
    · have := kk_le n (fun t => τ (t + 2)); omega
    · have := kk_le (n + 1) (fun t => τ (t + 1)); omega

theorem card_C : ∀ n τ, (C n τ).card ≤ 7 ^ kk n τ * 3 ^ (n - 2 * kk n τ)
  | 0, τ => by
    simp only [kk, mul_zero, Nat.sub_zero, pow_zero, one_mul]
    calc (C 0 τ).card ≤ (Fintype.piFinset fun _ : Fin 0 => Icc (-1 : ℤ) 1).card :=
          card_filter_le _ _
      _ = 1 := by rw [Fintype.card_piFinset]; simp
  | 1, τ => by
    simp only [kk, mul_zero, Nat.sub_zero, pow_zero, one_mul]
    calc (C 1 τ).card ≤ (Fintype.piFinset fun _ : Fin 1 => Icc (-1 : ℤ) 1).card :=
          card_filter_le _ _
      _ = 3 := by rw [Fintype.card_piFinset]; simp
  | n + 2, τ => by
    unfold kk
    split_ifs with h0
    · have ih := card_C n (fun t => τ (t + 2))
      have hk := kk_le n (fun t => τ (t + 2))
      have hinj : (C (n + 2) τ).card ≤ (allowed ×ˢ C n (fun t => τ (t + 2))).card := by
        apply card_le_card_of_injOn (fun f => ((f 0, f 1), Fin.tail (Fin.tail f)))
        · intro f hf
          rw [Finset.mem_coe, C, mem_filter, Fintype.mem_piFinset] at hf
          rw [Finset.mem_coe, mem_product]
          constructor
          · simp only [allowed, mem_filter, mem_product]
            refine ⟨⟨hf.1 0, hf.1 1⟩, ?_⟩
            have := hf.2 0 (by simp) h0
            simpa using this
          · rw [C, mem_filter, Fintype.mem_piFinset]
            refine ⟨fun t => hf.1 _, ?_⟩
            intro t ht hτ
            have := hf.2 t.succ.succ (by simp; omega) hτ
            simpa [Fin.tail] using this
        · intro f _ g _ hfg
          simp only [Prod.mk.injEq] at hfg
          obtain ⟨⟨h1, h2⟩, h3⟩ := hfg
          funext i
          refine Fin.cases h1 (fun i => Fin.cases ?_ (fun i => ?_) i) i
          · simpa using h2
          · exact congrFun h3 i
      rw [card_product, allowed_card] at hinj
      calc _ ≤ 7 * (C n (fun t => τ (t + 2))).card := hinj
        _ ≤ 7 * (7 ^ kk n (fun t => τ (t + 2)) * 3 ^ (n - 2 * kk n (fun t => τ (t + 2)))) :=
          Nat.mul_le_mul_left _ ih
        _ = _ := by
          rw [show n + 2 - 2 * (kk n (fun t => τ (t + 2)) + 1) =
            n - 2 * kk n (fun t => τ (t + 2)) by omega, pow_succ]
          ring
    · have ih := card_C (n + 1) (fun t => τ (t + 1))
      have hk := kk_le (n + 1) (fun t => τ (t + 1))
      have hinj : (C (n + 2) τ).card ≤ (Icc (-1 : ℤ) 1 ×ˢ C (n + 1) (fun t => τ (t + 1))).card := by
        apply card_le_card_of_injOn (fun f => (f 0, Fin.tail f))
        · intro f hf
          rw [Finset.mem_coe, C, mem_filter, Fintype.mem_piFinset] at hf
          rw [Finset.mem_coe, mem_product]
          refine ⟨hf.1 0, ?_⟩
          rw [C, mem_filter, Fintype.mem_piFinset]
          refine ⟨fun t => hf.1 _, ?_⟩
          intro t ht hτ
          have := hf.2 t.succ (by simp; omega) hτ
          simpa [Fin.tail] using this
        · intro f _ g _ hfg
          simp only [Prod.mk.injEq] at hfg
          obtain ⟨h1, h3⟩ := hfg
          funext i
          exact Fin.cases h1 (fun i => congrFun h3 i) i
      rw [card_product] at hinj
      have h3 : (Icc (-1 : ℤ) 1).card = 3 := by simp
      rw [h3] at hinj
      calc _ ≤ 3 * (C (n + 1) (fun t => τ (t + 1))).card := hinj
        _ ≤ 3 * (7 ^ kk (n + 1) (fun t => τ (t + 1)) *
            3 ^ (n + 1 - 2 * kk (n + 1) (fun t => τ (t + 1)))) := Nat.mul_le_mul_left _ ih
        _ = _ := by
          rw [show n + 2 - 2 * kk (n + 1) (fun t => τ (t + 1)) =
            (n + 1 - 2 * kk (n + 1) (fun t => τ (t + 1))) + 1 by omega, pow_succ]
          ring

def ones (n : ℕ) (τ : ℕ → Bool) : ℕ := ((range (n - 1)).filter (fun t => τ t = true)).card

theorem ones_succ (n : ℕ) (τ : ℕ → Bool) :
    ones (n + 2) τ = ones (n + 1) (fun t => τ (t + 1)) + (if τ 0 = true then 1 else 0) := by
  unfold ones
  rw [card_filter, card_filter, show n + 2 - 1 = n + 1 by omega,
    show n + 1 - 1 = n by omega, sum_range_succ']

/-- With no two consecutive constrained edges, `kk` counts the constrained edges. -/
theorem kk_eq : ∀ n τ, (∀ t, t + 2 < n → τ t = true → τ (t + 1) = false) → kk n τ = ones n τ
  | 0, τ, _ => by simp [kk, ones]
  | 1, τ, _ => by simp [kk, ones]
  | n + 2, τ, hadj => by
    unfold kk
    rw [ones_succ]
    split_ifs with h0
    · rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp [kk, ones]
      · have h1 : τ 1 = false := hadj 0 (by omega) h0
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have e := ones_succ m (fun t => τ (t + 1))
        have e2 : (fun t => (fun t => τ (t + 1)) (t + 1)) = (fun t => τ (t + 2)) := rfl
        rw [e2] at e
        simp only [zero_add, h1, Bool.false_eq_true, if_false, add_zero] at e
        have ih := kk_eq (m + 1) (fun t => τ (t + 2)) (fun t ht h => hadj (t + 2) (by omega) h)
        have e3 : ones (m + 1 + 1) (fun t => τ (t + 1)) = ones (m + 2) (fun t => τ (t + 1)) := rfl
        rw [e3, e, ih]
    · rw [add_zero]
      exact kk_eq (n + 1) (fun t => τ (t + 1)) (fun t ht h => hadj (t + 1) (by omega) h)

end CollatzConjecture.TwoLevelPairCount

import Collatz.Community.Ledger.PairedClockValuation

/- Optimal paired clocks, odd-M class slice
   (lean-123fedb21fbc).  Distinct from
   PairedClockValuation (v2(x)=5, K=3 classes): the
   odd-M parameters `e = v2(L+1) ≥ 3`, `K = e+2`,
   `P ≡ 3 (mod 4)` return class, and the `r ≥ 3`
   fixed-e obstruction parameters.  Sharp horizon,
   merger exclusion, and cofinality remain explicit
   unproved inputs; remainder released. -/

namespace PairedClockOddCore

/-- `e ≥ 3` with `2^e ∣ L+1` forces `8 ∣ L+1`, i.e.
    `L ≡ 7 (mod 8)`. -/
theorem l_mod8_of_e {L e : Nat} (he : 3 ≤ e)
    (h : 2 ^ e ∣ L + 1) : L % 8 = 7 := by
  obtain ⟨k, hk⟩ := h
  have h8 : 8 ∣ 2 ^ e := by
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 3 := ⟨e - 3, by omega⟩
    use 2 ^ j
    rw [pow_add]
    norm_num
    ring
  obtain ⟨m, hm⟩ := h8
  rw [hm] at hk
  obtain ⟨n, hn⟩ : ∃ n, L + 1 = 8 * n := ⟨m * k, by rw [hk]; ring⟩
  omega

/-- Horizon arithmetic: `K = e + 2` with `e ≥ 3` gives
    `K ≥ 5`, so the odd-M earliest return clock `M + K`
    is at least `M + 5`, strictly beyond the `K = 3`
    even-M clock `M + 3`. -/
theorem odd_horizon_beyond {M e : Nat} (he : 3 ≤ e) :
    M + 3 < M + (e + 2) ∧ 5 ≤ e + 2 := by omega

/-- Return class `P ≡ 3 (mod 4)` is exactly the odd
    class complementary to `P ≡ 1 (mod 4)` among odd
    `P`: every odd `P` is in exactly one. -/
theorem p_class_dichotomy {P : Nat} (hP : P % 2 = 1) :
    (P % 4 = 3 ∧ P % 4 ≠ 1) ∨ (P % 4 = 1 ∧ P % 4 ≠ 3) := by
  omega

/-- `P ≡ 3 (mod 4)` gives `3P + 1 ≡ 2 (mod 4)`, so
    `r = v2(3P+1) = 1` in that class; the `r ≥ 3`
    fixed-e obstruction therefore lives in the
    complementary class `P ≡ 1 (mod 4)`, where
    `4 ∣ 3P + 1` iff `P ≡ 1 (mod 4)`. -/
theorem three_p_plus_one {P : Nat} :
    (P % 4 = 3 → (3 * P + 1) % 4 = 2) ∧
    (4 ∣ 3 * P + 1 ↔ P % 4 = 1) := by
  constructor
  · intro h; omega
  · constructor
    · intro h; obtain ⟨k, hk⟩ := h; omega
    · intro h
      obtain ⟨k, hk⟩ : ∃ k, P = 4 * k + 1 := ⟨P / 4, by omega⟩
      use 3 * k + 1
      omega

/-- Assembly with horizon/merger/cofinality explicit. -/
theorem package
    (horizon merger cofinal : Prop)
    (hh : horizon) (hm : merger) (hc : cofinal)
    {M e : Nat} (he : 3 ≤ e) :
    horizon ∧ merger ∧ cofinal ∧ M + 3 < M + (e + 2) :=
  ⟨hh, hm, hc, (odd_horizon_beyond he).1⟩

end PairedClockOddCore

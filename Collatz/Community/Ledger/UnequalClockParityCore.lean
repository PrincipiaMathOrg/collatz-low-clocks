import Collatz.Community.Ledger.UnequalClockBoundsCore

/- Unequal-clock grid exclusion, seventh
   slice (lean-aca38d59d447): parity and
   mod-3 constraints forced by the trace
   equation `J + 2^k = 3^o`. Since `3^o`
   is odd, `k >= 1` forces `J` odd and
   `k = 0` forces `J` even; since
   `o >= 1` makes `3^o` divisible by 3,
   `J + 2^k` is divisible by 3, so
   `J % 3` is pinned by `k % 2`. Also
   `J = 0` iff `2^k = 3^o` iff `k = o = 0`.
   NOT proved: upper-arm vertex list,
   classification a + b in {E - 1, E},
   grid instantiation; explicit remaining
   inputs. -/

namespace UnequalClockParityCore

/-- `3^o` is odd. -/
theorem three_pow_odd (o : Nat) :
    Odd (3 ^ o) :=
  Odd.pow (by decide)

/-- If `k >= 1` then `J` is odd. -/
theorem j_odd_of_k_pos {J k o : Nat}
    (h : J + 2 ^ k = 3 ^ o) (hk : 1 ≤ k) :
    Odd J := by
  have hodd : Odd (J + 2 ^ k) := by
    rw [h]; exact three_pow_odd o
  have hev : Even (2 ^ k) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
      ⟨k - 1, by omega⟩
    rw [pow_succ]
    exact Even.mul_left (by decide) _
  obtain ⟨a, ha⟩ := hodd
  obtain ⟨b, hb⟩ := hev
  exact ⟨a - b, by omega⟩

/-- If `k = 0` then `J` is even. -/
theorem j_even_of_k_zero {J o : Nat}
    (h : J + 2 ^ 0 = 3 ^ o) : Even J := by
  have hodd : Odd (J + 1) := by
    simpa using h ▸ three_pow_odd o
  obtain ⟨m, hm⟩ := hodd
  exact ⟨m, by omega⟩

/-- If `o >= 1` then `3 ∣ J + 2^k`. -/
theorem three_dvd_of_o_pos {J k o : Nat}
    (h : J + 2 ^ k = 3 ^ o) (ho : 1 ≤ o) :
    3 ∣ J + 2 ^ k := by
  rw [h]
  obtain ⟨m, rfl⟩ : ∃ m, o = m + 1 :=
    ⟨o - 1, by omega⟩
  rw [pow_succ]
  exact ⟨3 ^ m, by ring⟩

/-- Mod-3 pin: if `o >= 1` and `k` even
    then `J % 3 = 2`; if `k` odd then
    `J % 3 = 1`. -/
theorem j_mod_three {J k o : Nat}
    (h : J + 2 ^ k = 3 ^ o) (ho : 1 ≤ o) :
    (Even k → J % 3 = 2) ∧
    (Odd k → J % 3 = 1) := by
  have hdvd := three_dvd_of_o_pos h ho
  obtain ⟨t, ht⟩ := hdvd
  constructor
  · rintro ⟨m, rfl⟩
    have h2 : (2 : Nat) ^ (m + m) % 3 = 1 := by
      rw [pow_add]
      have : (2 : Nat) ^ m % 3 = 1 ∨
          (2 : Nat) ^ m % 3 = 2 := by
        have hlt : (2 : Nat) ^ m % 3 < 3 :=
          Nat.mod_lt _ (by norm_num)
        have hne : (2 : Nat) ^ m % 3 ≠ 0 := by
          intro hz
          have : 3 ∣ 2 ^ m :=
            Nat.dvd_of_mod_eq_zero hz
          have := (Nat.Prime.dvd_of_dvd_pow
            (by norm_num : Nat.Prime 3) this)
          norm_num at this
        omega
      rcases this with h1 | h1 <;>
        rw [Nat.mul_mod, h1] <;> decide
    have hmod : (J + 2 ^ (m + m)) % 3 = 0 := by
      rw [ht]; omega
    omega
  · rintro ⟨m, rfl⟩
    have h4 : ∀ n : Nat, ((2 : Nat) ^ 2) ^ n % 3 = 1 := by
      intro n
      induction n with
      | zero => decide
      | succ n ih =>
        rw [pow_succ]
        omega
    have h2 : (2 : Nat) ^ (2 * m + 1) % 3 = 2 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, h4 m]
    have hmod : (J + 2 ^ (2 * m + 1)) % 3 = 0 := by
      rw [ht]; omega
    omega

/-- `J = 0` forces `k = o = 0`. -/
theorem j_zero_forces {k o : Nat}
    (h : 0 + 2 ^ k = 3 ^ o) :
    k = 0 ∧ o = 0 := by
  simp only [zero_add] at h
  constructor
  · by_contra hk
    have hev : Even (3 ^ o) := by
      rw [← h]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
        ⟨k - 1, by omega⟩
      rw [pow_succ]
      exact Even.mul_left (by decide) _
    obtain ⟨a, ha⟩ := hev
    obtain ⟨b, hb⟩ := three_pow_odd o
    omega
  · by_contra ho
    have h3 : 3 ∣ 2 ^ k := by
      rw [h]
      obtain ⟨m, rfl⟩ : ∃ m, o = m + 1 :=
        ⟨o - 1, by omega⟩
      rw [pow_succ]
      exact ⟨3 ^ m, by ring⟩
    have := Nat.Prime.dvd_of_dvd_pow
      (by norm_num : Nat.Prime 3) h3
    norm_num at this

/-- Package with upper-arm/classification
    explicit. -/
theorem package {J k o : Nat}
    (h : J + 2 ^ k = 3 ^ o)
    (upperArm classification : Prop)
    (hu : upperArm) (hc : classification) :
    upperArm ∧ classification ∧
      (1 ≤ k → Odd J) ∧
      (1 ≤ o → 3 ∣ J + 2 ^ k) :=
  ⟨hu, hc, fun hk => j_odd_of_k_pos h hk,
    fun ho => three_dvd_of_o_pos h ho⟩

end UnequalClockParityCore

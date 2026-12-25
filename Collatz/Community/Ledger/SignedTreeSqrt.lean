import Collatz.Community.Ledger.WidthSixDonorClock

/-! # Square-root bound for endpoints of signed inverse paths from `-1`

Formalizes the arithmetic core of the deep-slice barrier theorems of findings n-64042fbed8
(audit n-47b57078ed), in the Bool-sequence model of `CollatzConjecture.WidthSixDonorClock`
(@JulianJuan): a word is `s : ℕ → Bool`, `true` is the odd inverse `J`, `false` is `D`, and
`ValidUpTo s (-1) n` says that the first `n` letters form an integral inverse path from `-1`.

On magnitudes `Y = mag s (-1) k` the letters act by `D : Y ↦ 2Y` and `J : Y ↦ (2Y+1)/3`, the latter
only when `Y % 3 = 1` (`mag_zero`, `mag_succ_false`, `mag_succ_true`, `validUpTo_iff`). For a word
of `n` letters whose first letter is `D`, with `b = oddCount s n` letters `J` and endpoint
`N = mag s (-1) n`:

- `sqrt_bound`: `(3^b N)^2 ≤ 4^n (b+1)`;
- `one_lt_mag`: `1 < N` when `0 < n`;
- `tail_mod`: if the last `t ≥ 1` letters are `J`, then `N % 2^t = 1`;
- `odd_and_lt`: if the last letter is `J` and `h + b = n`, then `N % 2 = 1` and `N < 2^h`.

Everything is reused from `WidthSixDonorClock` (`vals_injective`, `mag_invariant`) except the
sharper telescoping `prod_sq_le_of_two_le` over distinct integers `≥ 2`. -/

namespace CollatzConjecture.SignedTreeSqrt

open Finset
open CollatzConjecture.WidthSixDonorClock

/-- `(1 + 1/(2j))^2 ≤ j/(j-1)`, telescoped over distinct integers `≥ 2`. -/
theorem prod_sq_le_of_two_le (S : Finset ℕ) (hS : ∀ j ∈ S, 2 ≤ j) :
    ∏ j ∈ S, (2 * j + 1) ^ 2 ≤ (S.card + 1) * ∏ j ∈ S, (2 * j) ^ 2 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ j ∈ s, 2 ≤ j := fun j hj => hS j (mem_insert_of_mem hj)
    have han : a ∉ s := fun h => lt_irrefl a (ha a h)
    have ha2 : 2 ≤ a := hS a (mem_insert_self a s)
    have hcard : s.card + 2 ≤ a := by
      have hsub : s ⊆ Finset.Ico 2 a := by
        intro j hj
        simp only [Finset.mem_Ico]
        exact ⟨hs j hj, ha j hj⟩
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Ico] at h1
      omega
    rw [prod_insert han, prod_insert han, card_insert_of_notMem han]
    have ih' := ih hs
    have key : (2 * a + 1) ^ 2 * (s.card + 1) ≤ (s.card + 1 + 1) * (2 * a) ^ 2 := by
      nlinarith [Nat.mul_le_mul_left a hcard]
    calc (2 * a + 1) ^ 2 * ∏ j ∈ s, (2 * j + 1) ^ 2
        ≤ (2 * a + 1) ^ 2 * ((s.card + 1) * ∏ j ∈ s, (2 * j) ^ 2) := Nat.mul_le_mul_left _ ih'
      _ = ((2 * a + 1) ^ 2 * (s.card + 1)) * ∏ j ∈ s, (2 * j) ^ 2 := by ring
      _ ≤ ((s.card + 1 + 1) * (2 * a) ^ 2) * ∏ j ∈ s, (2 * j) ^ 2 :=
          Nat.mul_le_mul_right _ key
      _ = (s.card + 1 + 1) * ((2 * a) ^ 2 * ∏ j ∈ s, (2 * j) ^ 2) := by ring

/-- A word whose first letter is `D` leaves the forward orbit of `-1` at once. -/
theorem off_orbit {s : ℕ → Bool} (h0 : s 0 = false) (q : ℕ) :
    Tz^[q] (-1 : ℤ) ≠ vals s (-1) 1 := by
  rw [Tz_neg_one_iterate]
  show (-1 : ℤ) ≠ invStep (s 0) (-1)
  rw [h0]
  decide

/-- The path starts at magnitude `1`. -/
theorem mag_zero (s : ℕ → Bool) : mag s (-1) 0 = 1 := by
  have hz : (-1 : ℤ) < 0 := by norm_num
  have hc := mag_cast (s := s) hz 0
  have h00 : vals s (-1) 0 = -1 := rfl
  omega

/-- The letter `D` doubles the magnitude. -/
theorem mag_succ_false {s : ℕ → Bool} {k : ℕ} (hs : s k = false) :
    mag s (-1) (k + 1) = 2 * mag s (-1) k := by
  have hz : (-1 : ℤ) < 0 := by norm_num
  have hs' : ¬ s k = true := by rw [hs]; decide
  have hb := mag_cast (s := s) hz k
  have hb' := mag_cast (s := s) hz (k + 1)
  have hstep : vals s (-1) (k + 1) = invStep (s k) (vals s (-1) k) := rfl
  rw [hstep] at hb'
  unfold invStep at hb'
  rw [if_neg hs'] at hb'
  omega

/-- The letter `J` is applied only to a magnitude `Y` with `Y % 3 = 1`, and sends it to
`(2Y+1)/3`. -/
theorem mag_succ_true {s : ℕ → Bool} {n k : ℕ} (hv : ValidUpTo s (-1) n) (hk : k < n)
    (hs : s k = true) :
    mag s (-1) k % 3 = 1 ∧ 3 * mag s (-1) (k + 1) = 2 * mag s (-1) k + 1 := by
  have hz : (-1 : ℤ) < 0 := by norm_num
  have h3 := hv k hk hs
  have hb := mag_cast (s := s) hz k
  have hb' := mag_cast (s := s) hz (k + 1)
  have hstep : vals s (-1) (k + 1) = invStep (s k) (vals s (-1) k) := rfl
  rw [hstep] at hb'
  unfold invStep at hb'
  rw [if_pos hs] at hb'
  constructor <;> omega

/-- Validity read on magnitudes: every `J` is applied to a magnitude `≡ 1 (mod 3)`. -/
theorem validUpTo_iff {s : ℕ → Bool} {n : ℕ} :
    ValidUpTo s (-1) n ↔ ∀ k < n, s k = true → mag s (-1) k % 3 = 1 := by
  have hz : (-1 : ℤ) < 0 := by norm_num
  unfold ValidUpTo
  constructor
  · intro hv k hk hs
    have h3 := hv k hk hs
    have hb := mag_cast (s := s) hz k
    omega
  · intro hm k hk hs
    have h3 := hm k hk hs
    have hb := mag_cast (s := s) hz k
    omega

/-- After the first letter `D`, every magnitude on the path is at least `2`. -/
theorem two_le_mag {s : ℕ → Bool} {n : ℕ} (h0 : s 0 = false) (hv : ValidUpTo s (-1) n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : 2 ≤ mag s (-1) k := by
  have hz : (-1 : ℤ) < 0 := by norm_num
  have hc := mag_cast (s := s) hz k
  have hneg := vals_neg (s := s) hz k
  have hne : vals s (-1) k ≠ -1 := by
    intro h
    have h' : vals s (-1) k = vals s (-1) 0 := h
    have hk0 := vals_injective hv (fun _ q => off_orbit h0 q) k 0 hkn (Nat.zero_le n) h'
    omega
  omega

/-- The endpoint of a nonempty word whose first letter is `D` exceeds `1`. -/
theorem one_lt_mag {s : ℕ → Bool} {n : ℕ} (hn : 0 < n) (h0 : s 0 = false)
    (hv : ValidUpTo s (-1) n) : 1 < mag s (-1) n := by
  have h2 := two_le_mag h0 hv (k := n) (by omega) le_rfl
  omega

/-- **Square-root bound.** For a word of `n` letters whose first letter is `D`, with
`b = oddCount s n` letters `J` and endpoint `N = mag s (-1) n`: `(3^b N)^2 ≤ 4^n (b+1)`. -/
theorem sqrt_bound {s : ℕ → Bool} {n : ℕ} (h0 : s 0 = false) (hv : ValidUpTo s (-1) n) :
    (3 ^ oddCount s n * mag s (-1) n) ^ 2 ≤ 4 ^ n * (oddCount s n + 1) := by
  have hz : (-1 : ℤ) < 0 := by norm_num
  have hoff : 0 < n → ∀ q, Tz^[q] (-1 : ℤ) ≠ vals s (-1) 1 := fun _ q => off_orbit h0 q
  set F := (range n).filter (fun i => s i = true) with hF
  have hinv := mag_invariant hz hv n le_rfl
  have hm0 : mag s (-1) 0 = 1 := mag_zero s
  have hge : ∀ i ∈ F, 2 ≤ mag s (-1) i := by
    intro i hi
    have hin : i < n := by simp [hF] at hi; exact hi.1
    have hsi : s i = true := by simp [hF] at hi; exact hi.2
    have hi1 : 1 ≤ i := by
      by_contra hcon
      have hi0 : i = 0 := by omega
      rw [hi0, h0] at hsi
      exact absurd hsi (by decide)
    exact two_le_mag h0 hv hi1 (le_of_lt hin)
  have hinj : Set.InjOn (mag s (-1)) F := by
    intro i hi j hj hij
    have hi' : i < n := by simp [hF] at hi; exact hi.1
    have hj' : j < n := by simp [hF] at hj; exact hj.1
    have ci := mag_cast (s := s) hz i
    have cj := mag_cast (s := s) hz j
    apply vals_injective hv hoff i j (by omega) (by omega)
    have : (mag s (-1) i : ℤ) = mag s (-1) j := by rw [hij]
    omega
  set S := F.image (mag s (-1)) with hS
  have hcardS : S.card = oddCount s n := by
    rw [hS, card_image_of_injOn hinj]; rfl
  have hSge : ∀ x ∈ S, 2 ≤ x := by
    intro x hx
    rw [hS, mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact hge i hi
  have hbound := prod_sq_le_of_two_le S hSge
  rw [hcardS] at hbound
  have e1 : ∏ i ∈ F, (2 * mag s (-1) i) ^ 2 = ∏ x ∈ S, (2 * x) ^ 2 := by
    rw [hS, prod_image hinj]
  have e2 : ∏ i ∈ F, (2 * mag s (-1) i + 1) ^ 2 = ∏ x ∈ S, (2 * x + 1) ^ 2 := by
    rw [hS, prod_image hinj]
  set P := ∏ i ∈ F, (2 * mag s (-1) i) with hP
  set Q := ∏ i ∈ F, (2 * mag s (-1) i + 1) with hQ
  have hPsq : P ^ 2 = ∏ x ∈ S, (2 * x) ^ 2 := by rw [hP, ← prod_pow, e1]
  have hQsq : Q ^ 2 = ∏ x ∈ S, (2 * x + 1) ^ 2 := by rw [hQ, ← prod_pow, e2]
  have hPpos : 0 < P := by
    rw [hP]
    apply prod_pos
    intro i hi
    have := hge i hi
    omega
  rw [hm0] at hinv
  have hsq : (mag s (-1) n) ^ 2 * 9 ^ oddCount s n * P ^ 2 = 4 ^ n * Q ^ 2 := by
    have := congrArg (fun x => x ^ 2) hinv
    calc (mag s (-1) n) ^ 2 * 9 ^ oddCount s n * P ^ 2
        = (mag s (-1) n * 3 ^ oddCount s n * P) ^ 2 := by
          rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul, mul_comm 2 (oddCount s n), pow_mul]
          ring
      _ = (1 * 2 ^ n * Q) ^ 2 := this
      _ = 4 ^ n * Q ^ 2 := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 n, pow_mul]
          ring
  have hle : (mag s (-1) n) ^ 2 * 9 ^ oddCount s n * P ^ 2 ≤
      (4 ^ n * (oddCount s n + 1)) * P ^ 2 := by
    rw [hsq, hQsq]
    calc 4 ^ n * ∏ x ∈ S, (2 * x + 1) ^ 2
        ≤ 4 ^ n * ((oddCount s n + 1) * ∏ x ∈ S, (2 * x) ^ 2) :=
          Nat.mul_le_mul_left _ hbound
      _ = (4 ^ n * (oddCount s n + 1)) * P ^ 2 := by rw [hPsq]; ring
  have hP2 : 0 < P ^ 2 := pow_pos hPpos 2
  have h1 : (mag s (-1) n) ^ 2 * 9 ^ oddCount s n ≤ 4 ^ n * (oddCount s n + 1) :=
    Nat.le_of_mul_le_mul_right hle hP2
  calc (3 ^ oddCount s n * mag s (-1) n) ^ 2
      = (mag s (-1) n) ^ 2 * 9 ^ oddCount s n := by
        rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul, mul_comm 2 (oddCount s n), pow_mul]
        ring
    _ ≤ 4 ^ n * (oddCount s n + 1) := h1

/-- Along `j` consecutive letters `J` starting at index `k0`:
`3^j (Y_{k0+j} - 1) = 2^j (Y_{k0} - 1)`, written without subtraction. -/
theorem tail_identity {s : ℕ → Bool} {n k0 : ℕ} (hv : ValidUpTo s (-1) n) :
    ∀ j, k0 + j ≤ n → (∀ i, k0 ≤ i → i < k0 + j → s i = true) →
      3 ^ j * mag s (-1) (k0 + j) + 2 ^ j = 2 ^ j * mag s (-1) k0 + 3 ^ j := by
  intro j
  induction j with
  | zero =>
    intro _ _
    simp
  | succ j ih =>
    intro hjn htail
    have IH := ih (by omega) (fun i hi1 hi2 => htail i hi1 (by omega))
    have hs : s (k0 + j) = true := htail (k0 + j) (by omega) (by omega)
    have hrel := (mag_succ_true hv (show k0 + j < n by omega) hs).2
    have h3 : 3 ^ j * (3 * mag s (-1) (k0 + j + 1)) = 3 ^ j * (2 * mag s (-1) (k0 + j) + 1) := by
      rw [hrel]
    rw [show k0 + (j + 1) = k0 + j + 1 by omega, pow_succ, pow_succ]
    first
      | linarith [h3, IH]
      | nlinarith [h3, IH]

/-- **Tail congruence.** If the last `t ≥ 1` letters are `J`, the endpoint is `1` modulo `2^t`. -/
theorem tail_mod {s : ℕ → Bool} {n t : ℕ} (hv : ValidUpTo s (-1) n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (htail : ∀ i, n - t ≤ i → i < n → s i = true) : mag s (-1) n % 2 ^ t = 1 := by
  have hz : (-1 : ℤ) < 0 := by norm_num
  have hid := tail_identity (k0 := n - t) hv t (by omega)
    (fun i hi1 hi2 => htail i hi1 (by omega))
  rw [show n - t + t = n by omega] at hid
  have hN : 1 ≤ mag s (-1) n := by
    have c1 := mag_cast (s := s) hz n
    have c2 := vals_neg (s := s) hz n
    omega
  have hY : 1 ≤ mag s (-1) (n - t) := by
    have c1 := mag_cast (s := s) hz (n - t)
    have c2 := vals_neg (s := s) hz (n - t)
    omega
  obtain ⟨N', hN'⟩ : ∃ N', mag s (-1) n = N' + 1 := ⟨mag s (-1) n - 1, by omega⟩
  obtain ⟨Y', hY'⟩ : ∃ Y', mag s (-1) (n - t) = Y' + 1 := ⟨mag s (-1) (n - t) - 1, by omega⟩
  rw [hN', hY'] at hid
  have hmul : 3 ^ t * N' = 2 ^ t * Y' := by
    first
      | linarith [hid]
      | nlinarith [hid]
  have hcop : Nat.Coprime (2 ^ t) (3 ^ t) := (by decide : Nat.Coprime 2 3).pow t t
  have h2 : 2 ^ t ∣ 3 ^ t * N' := ⟨Y', hmul⟩
  have hdvd : 2 ^ t ∣ N' := by
    first
      | exact hcop.dvd_of_dvd_mul_left h2
      | exact hcop.dvd_of_dvd_mul_right (by rw [Nat.mul_comm]; exact h2)
  obtain ⟨q, hq⟩ := hdvd
  have h2t : 1 < 2 ^ t := by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht1
  rw [hN', hq]
  first
    | rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2t]
    | rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2t]
    | simp [Nat.add_mod, Nat.mod_eq_of_lt h2t]

theorem four_pow_lt_nine_pow (b : ℕ) (hb : 1 ≤ b) : 4 ^ b * (b + 1) < 9 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    have h9 : 0 < 9 ^ b := by positivity
    rw [pow_succ, pow_succ]
    nlinarith [ih, h9, Nat.zero_le (4 ^ b * b)]

/-- **Words ending in `J`.** If the last letter is `J` and the word has `h` letters `D`
(`h + b = n`), the endpoint is odd and smaller than `2^h`. -/
theorem odd_and_lt {s : ℕ → Bool} {n h : ℕ} (hn : 0 < n) (h0 : s 0 = false)
    (hv : ValidUpTo s (-1) n) (hlast : s (n - 1) = true) (hh : h + oddCount s n = n) :
    mag s (-1) n % 2 = 1 ∧ mag s (-1) n < 2 ^ h := by
  constructor
  · have ht := tail_mod (t := 1) hv le_rfl (by omega)
      (fun i hi1 hi2 => by
        have hi : i = n - 1 := by omega
        rw [hi]
        exact hlast)
    rw [pow_one] at ht
    exact ht
  · have hb : 1 ≤ oddCount s n := by
      obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hlast' : s k = true := by
        have hk' : n - 1 = k := by omega
        rw [hk'] at hlast
        exact hlast
      rw [hk, oddCount_succ, if_pos hlast']
      omega
    have hsq := sqrt_bound h0 hv
    have h49 := four_pow_lt_nine_pow (oddCount s n) hb
    have e : 4 ^ n = 4 ^ h * 4 ^ oddCount s n := by rw [← pow_add, hh]
    by_contra hcon
    have hge : 2 ^ h ≤ mag s (-1) n := not_lt.mp hcon
    have h1 : (2 ^ h) ^ 2 ≤ (mag s (-1) n) ^ 2 := Nat.pow_le_pow_left hge 2
    have e4 : (2 ^ h) ^ 2 = 4 ^ h := by
      rw [← pow_mul, mul_comm, pow_mul] <;> norm_num
    rw [e4] at h1
    have e9 : (3 ^ oddCount s n * mag s (-1) n) ^ 2 =
        9 ^ oddCount s n * (mag s (-1) n) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm (oddCount s n) 2, pow_mul] <;> norm_num
    have hApos : 0 < 4 ^ h := by positivity
    have step1 : 9 ^ oddCount s n * 4 ^ h ≤ (4 ^ oddCount s n * (oddCount s n + 1)) * 4 ^ h := by
      calc 9 ^ oddCount s n * 4 ^ h
          ≤ 9 ^ oddCount s n * (mag s (-1) n) ^ 2 := Nat.mul_le_mul_left _ h1
        _ = (3 ^ oddCount s n * mag s (-1) n) ^ 2 := e9.symm
        _ ≤ 4 ^ n * (oddCount s n + 1) := hsq
        _ = (4 ^ oddCount s n * (oddCount s n + 1)) * 4 ^ h := by rw [e]; ring
    have step2 : (4 ^ oddCount s n * (oddCount s n + 1)) * 4 ^ h < 9 ^ oddCount s n * 4 ^ h :=
      Nat.mul_lt_mul_of_pos_right h49 hApos
    exact absurd (lt_of_le_of_lt step1 step2) (lt_irrefl _)

end CollatzConjecture.SignedTreeSqrt

#print axioms CollatzConjecture.SignedTreeSqrt.prod_sq_le_of_two_le
#print axioms CollatzConjecture.SignedTreeSqrt.validUpTo_iff
#print axioms CollatzConjecture.SignedTreeSqrt.sqrt_bound
#print axioms CollatzConjecture.SignedTreeSqrt.one_lt_mag
#print axioms CollatzConjecture.SignedTreeSqrt.tail_mod
#print axioms CollatzConjecture.SignedTreeSqrt.odd_and_lt

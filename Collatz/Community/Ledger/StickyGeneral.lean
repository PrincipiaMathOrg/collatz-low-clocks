import Mathlib
import Collatz.Community.Ledger.Sticky

/-!
# The sticky inequality `F_N((9x+5)/4) ≤ F_N(x)` and the endpoint identity, for every `N ≥ 2`

Part lean-f347fb70f20a (@tcejvan19's claim, checked there at `N = 6, 8, 10, 12`).
Definitions are those of `Sticky.lean`: `Cheap n J r` is `F_n(r) ≤ J`, `WordA n J r a`
an exact-total-`J` word with constant `a`, `IsMin n J r` is `F_n(r) = J`.

Mechanism: `z + 1 = (9/4)(x + 1)`, i.e. `x` is two zero-exponent blocks `E^0 O` behind `z`
(`(2z-1)/3 ≡ (3x+1)/2`, `(2·that-1)/3 ≡ x`). Hence `F_N(z) ≤ F_{N-2}(x) ≤ F_N(x)`
(`sticky_le`). If `F_N(z) = F_N(x) = J`, every min-cost word of `x` must end in two zero
blocks; with `w = w'00` on `x` and `00w'` on `z` the constants are `a1 = 4a' + 5·3^(N-2)` and
`a2 = 5·2^(N-2+J) + 9a'`, which gives `9a1 + 5·2^(N+J) = 4a2 + 5·3^N` (`sticky_endpoint`).
-/

namespace StickyGeneral

open Sticky

theorem mod3_of {k r r' : ℕ} (hk : 0 < k) (h : r ≡ r' [MOD 3 ^ k]) : r % 3 = r' % 3 :=
  Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega)) h

theorem div3_congr {e r r' : ℕ} (h : r % 3 = r' % 3) (hr : r % 3 ≠ 0)
    (hd : (2 ^ (e + 1) * r - 1) % 3 = 0) : (2 ^ (e + 1) * r' - 1) % 3 = 0 := by
  have hm : (2 ^ (e + 1) * r) % 3 = (2 ^ (e + 1) * r') % 3 := by
    rw [Nat.mul_mod, h, ← Nat.mul_mod]
  have hr' : r' % 3 ≠ 0 := by omega
  have hpos : 0 < 2 ^ (e + 1) * r' := Nat.mul_pos (by positivity) (by omega)
  have hpos' : 0 < 2 ^ (e + 1) * r := Nat.mul_pos (by positivity) (by omega)
  omega

/-- `stepRes n r e` depends on `r` only modulo `3^(n+2)`. -/
theorem stepRes_congr {n r r' e : ℕ} (h : r ≡ r' [MOD 3 ^ (n + 1 + 1)])
    (hr : r % 3 ≠ 0) (hr' : r' % 3 ≠ 0)
    (hd : (2 ^ (e + 1) * r - 1) % 3 = 0) (hd' : (2 ^ (e + 1) * r' - 1) % 3 = 0) :
    stepRes n r e = stepRes n r' e := by
  have hpos : 1 ≤ 2 ^ (e + 1) * r := Nat.mul_pos (by positivity) (by omega)
  have hpos' : 1 ≤ 2 ^ (e + 1) * r' := Nat.mul_pos (by positivity) (by omega)
  have hA : 2 ^ (e + 1) * r - 1 + 1 ≡ 2 ^ (e + 1) * r' - 1 + 1 [MOD 3 ^ (n + 1 + 1)] := by
    rw [Nat.sub_add_cancel hpos, Nat.sub_add_cancel hpos']
    exact Nat.ModEq.mul_left _ h
  have hA' := Nat.ModEq.add_right_cancel' 1 hA
  obtain ⟨a, ha⟩ : 3 ∣ 2 ^ (e + 1) * r - 1 := Nat.dvd_of_mod_eq_zero hd
  obtain ⟨a', ha'⟩ : 3 ∣ 2 ^ (e + 1) * r' - 1 := Nat.dvd_of_mod_eq_zero hd'
  unfold stepRes
  rw [ha, ha'] at hA' ⊢
  rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 3),
    Nat.mul_div_cancel_left _ (by norm_num : 0 < 3)]
  rw [show (3 : ℕ) ^ (n + 1 + 1) = 3 * 3 ^ (n + 1) by ring] at hA'
  exact Nat.ModEq.mul_left_cancel' (by norm_num) hA'

/-- `F_n` depends only on the residue modulo `3^(n+1)`. -/
theorem cheap_congr : ∀ n J r r', r ≡ r' [MOD 3 ^ (n + 1)] → Cheap n J r → Cheap n J r'
  | 0, J, r, r', h, hc => by
    have h3 := mod3_of (by omega) h
    have hc' : r % 3 ≠ 0 := hc
    show r' % 3 ≠ 0
    omega
  | n + 1, J, r, r', h, hc => by
    obtain ⟨hr, e, he, hd, hrec⟩ := hc
    have h3 := mod3_of (by omega) h
    have hr' : r' % 3 ≠ 0 := by omega
    have hd' := div3_congr h3 hr hd
    refine ⟨hr', e, he, hd', ?_⟩
    rw [← stepRes_congr h hr hr' hd hd']
    exact hrec

/-- The same for exact words (the constant `a` does not see the residues). -/
theorem wordA_congr : ∀ n J r r' a, r ≡ r' [MOD 3 ^ (n + 1)] → WordA n J r a → WordA n J r' a
  | 0, J, r, r', a, h, hw => by
    obtain ⟨hr, hJ, ha⟩ := hw
    have h3 := mod3_of (by omega) h
    exact ⟨by omega, hJ, ha⟩
  | n + 1, J, r, r', a, h, hw => by
    obtain ⟨hr, e, a', he, hd, hrec, ha⟩ := hw
    have h3 := mod3_of (by omega) h
    have hr' : r' % 3 ≠ 0 := by omega
    have hd' := div3_congr h3 hr hd
    refine ⟨hr', e, a', he, hd', ?_, ha⟩
    rw [← stepRes_congr h hr hr' hd hd']
    exact hrec

theorem stepRes_trunc (m r e : ℕ) : stepRes (m + 2) r e ≡ stepRes m r e [MOD 3 ^ (m + 1)] := by
  unfold stepRes Nat.ModEq
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (by omega : m + 1 ≤ m + 2 + 1)), Nat.mod_mod]

/-- Dropping the last two blocks: `F_m(r) ≤ F_{m+2}(r)`. -/
theorem cheap_trunc : ∀ m J r, Cheap (m + 2) J r → Cheap m J r
  | 0, J, r, h => h.1
  | m + 1, J, r, h => by
    obtain ⟨hr, e, he, hd, hrec⟩ := h
    have h' := cheap_trunc m (J - e) _ hrec
    exact ⟨hr, e, he, hd, cheap_congr m (J - e) _ _ (stepRes_trunc m r e) h'⟩

/-- A cheap word has an exact-total word below it. -/
theorem cheap_word : ∀ n J r, Cheap n J r → ∃ J' a, J' ≤ J ∧ WordA n J' r a
  | 0, J, r, h => ⟨0, 0, Nat.zero_le _, h, rfl, rfl⟩
  | n + 1, J, r, h => by
    obtain ⟨hr, e, he, hd, hrec⟩ := h
    obtain ⟨J', a', hJ', hw⟩ := cheap_word n (J - e) _ hrec
    refine ⟨J' + e, 2 ^ (n + (J' + e) - e) + 3 * a', by omega, hr, e, a', by omega, hd, ?_, rfl⟩
    rw [Nat.add_sub_cancel]
    exact hw

/-- Splitting off the last two blocks `E^{e1} O, E^{e2} O` of a word. -/
theorem wordA_split : ∀ m J r a, WordA (m + 2) J r a →
    ∃ J1 e1 e2 a', WordA m J1 r a' ∧ J = J1 + e1 + e2 ∧
      a = 2 ^ (e1 + e2 + 2) * a' + (2 ^ (e2 + 1) + 3) * 3 ^ m
  | 0, J, r, a, hw => by
    have hw0 : r % 3 ≠ 0 ∧ ∃ e1 b, e1 ≤ J ∧ (2 ^ (e1 + 1) * r - 1) % 3 = 0 ∧
        WordA 1 (J - e1) (stepRes 1 r e1) b ∧ a = 2 ^ (1 + J - e1) + 3 * b := hw
    obtain ⟨hr, e1, b, he1, hd1, hw1, ha⟩ := hw0
    have hw1' : stepRes 1 r e1 % 3 ≠ 0 ∧ ∃ e2 c, e2 ≤ J - e1 ∧
        (2 ^ (e2 + 1) * stepRes 1 r e1 - 1) % 3 = 0 ∧
        WordA 0 (J - e1 - e2) (stepRes 0 (stepRes 1 r e1) e2) c ∧
        b = 2 ^ (0 + (J - e1) - e2) + 3 * c := hw1
    obtain ⟨hr1, e2, c, he2, hd2, hw2, hb⟩ := hw1'
    have hw2' : stepRes 0 (stepRes 1 r e1) e2 % 3 ≠ 0 ∧ J - e1 - e2 = 0 ∧ c = 0 := hw2
    obtain ⟨hr2, hJ, hc⟩ := hw2'
    refine ⟨0, e1, e2, 0, ⟨hr, rfl, rfl⟩, by omega, ?_⟩
    rw [ha, hb, hc]
    have key : ∀ p q : ℕ, p = e2 + 1 → q = 0 →
        2 ^ p + 3 * (2 ^ q + 3 * 0) = 2 ^ (e1 + e2 + 2) * 0 + (2 ^ (e2 + 1) + 3) * 3 ^ 0 := by
      rintro p q rfl rfl; ring
    exact key _ _ (by omega) (by omega)
  | m + 1, J, r, a, hw => by
    obtain ⟨hr, e, b, he, hd, hrec, ha⟩ := hw
    obtain ⟨J1, e1, e2, b', hw', hJ, hb⟩ := wordA_split m (J - e) _ b hrec
    have hpre : WordA m (J1 + e - e) (stepRes m r e) b' := by
      rw [Nat.add_sub_cancel]
      exact wordA_congr m J1 _ _ b' (stepRes_trunc m r e) hw'
    refine ⟨J1 + e, e1, e2, 2 ^ (m + (J1 + e) - e) + 3 * b',
      ⟨hr, e, b', by omega, hd, hpre, rfl⟩, by omega, ?_⟩
    rw [ha, hb]
    have key : ∀ p q : ℕ, p = m + J1 + e1 + e2 + 2 → q = m + J1 →
        2 ^ p + 3 * (2 ^ (e1 + e2 + 2) * b' + (2 ^ (e2 + 1) + 3) * 3 ^ m) =
          2 ^ (e1 + e2 + 2) * (2 ^ q + 3 * b') + (2 ^ (e2 + 1) + 3) * 3 ^ (m + 1) := by
      rintro p q rfl rfl; ring
    exact key _ _ (by omega) (by omega)

/-- The two zero blocks from `z` to `x`, as residues. -/
theorem core {n x z : ℕ} (hz : 4 * z ≡ 9 * x + 5 [MOD 3 ^ (n + 3)]) :
    z % 3 ≠ 0 ∧ (2 ^ (0 + 1) * z - 1) % 3 = 0 ∧
    stepRes (n + 1) z 0 % 3 ≠ 0 ∧ (2 ^ (0 + 1) * stepRes (n + 1) z 0 - 1) % 3 = 0 ∧
    x ≡ stepRes n (stepRes (n + 1) z 0) 0 [MOD 3 ^ (n + 1)] := by
  have hz3 : z % 3 = 2 := by
    have := mod3_of (by omega) hz
    omega
  have two : (2 : ℕ) ^ (0 + 1) = 2 := by norm_num
  obtain ⟨a, ha⟩ : ∃ a, 2 * z - 1 = 3 * a := ⟨(2 * z - 1) / 3, by omega⟩
  have hw : stepRes (n + 1) z 0 = a % 3 ^ (n + 1 + 1) := by
    unfold stepRes
    rw [two, ha, Nat.mul_div_cancel_left _ (by norm_num : 0 < 3)]
  have h2a : 2 * a ≡ 3 * x + 1 [MOD 3 ^ (n + 1 + 1)] := by
    have e2 : 4 * z = 3 * (2 * a) + 2 := by omega
    have e3 : 9 * x + 5 = 3 * (3 * x + 1) + 2 := by ring
    have e1 : (3 : ℕ) ^ (n + 3) = 3 * 3 ^ (n + 1 + 1) := by ring
    rw [e2, e3, e1] at hz
    exact Nat.ModEq.mul_left_cancel' (by norm_num) (Nat.ModEq.add_right_cancel' 2 hz)
  obtain ⟨w, hwdef⟩ : ∃ w, a % 3 ^ (n + 1 + 1) = w := ⟨_, rfl⟩
  rw [hwdef] at hw
  have h2w : 2 * w ≡ 3 * x + 1 [MOD 3 ^ (n + 1 + 1)] := by
    rw [← hwdef]
    exact (Nat.ModEq.mul_left 2 (Nat.mod_modEq a _)).trans h2a
  have hw3 : w % 3 = 2 := by
    have := mod3_of (by omega) h2w
    omega
  obtain ⟨v, hv⟩ : ∃ v, 2 * w - 1 = 3 * v := ⟨(2 * w - 1) / 3, by omega⟩
  have hsv : stepRes n w 0 = v % 3 ^ (n + 1) := by
    unfold stepRes
    rw [two, hv, Nat.mul_div_cancel_left _ (by norm_num : 0 < 3)]
  have hvx : v ≡ x [MOD 3 ^ (n + 1)] := by
    have e : 2 * w = 3 * v + 1 := by omega
    rw [e] at h2w
    have h3 := Nat.ModEq.add_right_cancel' 1 h2w
    rw [show (3 : ℕ) ^ (n + 1 + 1) = 3 * 3 ^ (n + 1) by ring] at h3
    exact Nat.ModEq.mul_left_cancel' (by norm_num) h3
  refine ⟨by omega, by rw [two]; omega, by rw [hw]; omega, by rw [hw, two]; omega, ?_⟩
  rw [hw, hsv]
  exact hvx.symm.trans (Nat.mod_modEq v _).symm

/-- Two zero blocks in front of a word of `x` give a word of `z` with the same total. -/
theorem two_zero {n J x z : ℕ} (hz : 4 * z ≡ 9 * x + 5 [MOD 3 ^ (n + 3)])
    (hx : Cheap n J x) : Cheap (n + 2) J z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := core hz
  refine ⟨h1, 0, Nat.zero_le _, h2, ?_⟩
  refine ⟨h3, 0, Nat.zero_le _, h4, ?_⟩
  simp only [Nat.sub_zero]
  exact cheap_congr n J x _ h5 hx

theorem two_zero_word {n J x z a : ℕ} (hz : 4 * z ≡ 9 * x + 5 [MOD 3 ^ (n + 3)])
    (hx : WordA n J x a) : WordA (n + 2) J z (5 * 2 ^ (n + J) + 9 * a) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := core hz
  refine ⟨h1, 0, 2 ^ (n + (J - 0) - 0) + 3 * a, Nat.zero_le _, h2,
    ⟨h3, 0, a, Nat.zero_le _, h4, ?_, rfl⟩, ?_⟩
  · simp only [Nat.sub_zero]
    exact wordA_congr n J x _ a h5 hx
  · have key : ∀ p q : ℕ, p = n + J + 1 → q = n + J →
        5 * 2 ^ (n + J) + 9 * a = 2 ^ p + 3 * (2 ^ q + 3 * a) := by
      rintro p q rfl rfl; ring
    exact key _ _ (by omega) (by omega)

/-- **Sticky inequality** at every `N = n + 2`: `F_N(x) ≤ J` implies `F_N(z) ≤ J`,
for every residue `z` with `4z ≡ 9x + 5 (mod 3^(N+1))`. -/
theorem sticky_le {n J x z : ℕ} (hz : 4 * z ≡ 9 * x + 5 [MOD 3 ^ (n + 3)])
    (hx : Cheap (n + 2) J x) : Cheap (n + 2) J z :=
  two_zero hz (cheap_trunc n J x hx)

/-- The same in terms of exact minima: `F_N(z) ≤ F_N(x)`. -/
theorem sticky_min_le {n J J' x z : ℕ} (hz : 4 * z ≡ 9 * x + 5 [MOD 3 ^ (n + 3)])
    (hx : Sticky.IsMin (n + 2) J x) (hzm : Sticky.IsMin (n + 2) J' z) : J' ≤ J := by
  rcases Nat.lt_or_ge J J' with h | h
  · exact absurd (sticky_le hz hx.1) (hzm.2 J h)
  · exact h

/-- **Endpoint identity** at every `N = m + 2`: if `F_N(x) = F_N(z) = J` there are min-cost
words on both arms with `9 a1 + 5·2^(N+J) = 4 a2 + 5·3^N` (i.e. `d' = 5/4`). -/
theorem sticky_endpoint {m J x z : ℕ} (hz : 4 * z ≡ 9 * x + 5 [MOD 3 ^ (m + 3)])
    (hx : Sticky.IsMin (m + 2) J x) (hzm : Sticky.IsMin (m + 2) J z) :
    ∃ a1 a2, WordA (m + 2) J x a1 ∧ WordA (m + 2) J z a2 ∧
      9 * a1 + 5 * 2 ^ (m + 2 + J) = 4 * a2 + 5 * 3 ^ (m + 2) := by
  obtain ⟨J0, a1, hJ0, hw1⟩ := cheap_word _ _ _ hx.1
  have hJ0' : J0 = J := by
    rcases Nat.lt_or_ge J0 J with h | h
    · exact absurd (wordA_cheap _ _ _ _ hw1) (hx.2 J0 h)
    · omega
  rw [hJ0'] at hw1
  obtain ⟨J1, e1, e2, a', hw', hJ, ha1⟩ := wordA_split _ _ _ _ hw1
  have hwz := two_zero_word hz hw'
  have hJ1 : J1 = J := by
    rcases Nat.lt_or_ge J1 J with h | h
    · exact absurd (wordA_cheap _ _ _ _ hwz) (hzm.2 J1 h)
    · omega
  rw [hJ1] at hwz
  refine ⟨a1, _, hw1, hwz, ?_⟩
  have he1 : e1 = 0 := by omega
  have he2 : e2 = 0 := by omega
  rw [ha1, he1, he2]
  ring

/-- In the equality case every min-cost word of `x` ends in two zero blocks. -/
theorem min_word_ends_zero {m J x z a : ℕ} (hz : 4 * z ≡ 9 * x + 5 [MOD 3 ^ (m + 3)])
    (hzm : Sticky.IsMin (m + 2) J z) (hw : WordA (m + 2) J x a) :
    ∃ a', WordA m J x a' ∧ a = 4 * a' + 5 * 3 ^ m := by
  obtain ⟨J1, e1, e2, a', hw', hJ, ha⟩ := wordA_split _ _ _ _ hw
  have hwz := two_zero_word hz hw'
  have hJ1 : J1 = J := by
    rcases Nat.lt_or_ge J1 J with h | h
    · exact absurd (wordA_cheap _ _ _ _ hwz) (hzm.2 J1 h)
    · omega
  have he1 : e1 = 0 := by omega
  have he2 : e2 = 0 := by omega
  refine ⟨a', by rw [← hJ1]; exact hw', ?_⟩
  rw [ha, he1, he2]
  ring

/-- Sanity link to `Sticky.lean`: the general theorem recovers `sticky_endpoint_6`
(for every `x`, not only `x < 3^7`) without the kernel `decide` table. -/
theorem endpoint_6 (x J : ℕ) (hx : Sticky.IsMin 6 J x) (hzm : Sticky.IsMin 6 J (zRes x)) :
    ∃ a1 a2, WordA 6 J x a1 ∧ WordA 6 J (zRes x) a2 ∧
      9 * a1 + 5 * 2 ^ (6 + J) = 4 * a2 + 5 * 3 ^ 6 := by
  have hz : 4 * zRes x ≡ 9 * x + 5 [MOD 3 ^ (4 + 3)] := by
    rw [show (3 : ℕ) ^ (4 + 3) = 2187 by norm_num]
    exact (zRes_spec x).1
  obtain ⟨a1, a2, h1, h2, h3⟩ := sticky_endpoint (m := 4) hz hx hzm
  have e : 4 + 2 + J = 6 + J := by omega
  rw [e] at h3
  exact ⟨a1, a2, h1, h2, h3⟩

/-- And the inequality at `N = 6`: `F_6(zRes x) ≤ F_6(x)`. -/
theorem le_6 (x J : ℕ) (hx : Cheap 6 J x) : Cheap 6 J (zRes x) := by
  have hz : 4 * zRes x ≡ 9 * x + 5 [MOD 3 ^ (4 + 3)] := by
    rw [show (3 : ℕ) ^ (4 + 3) = 2187 by norm_num]
    exact (zRes_spec x).1
  exact sticky_le (n := 4) hz hx

end StickyGeneral

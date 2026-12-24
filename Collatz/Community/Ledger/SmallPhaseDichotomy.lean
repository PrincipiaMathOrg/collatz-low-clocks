import Mathlib.Tactic

set_option maxHeartbeats 1000000

namespace CollatzConjecture.SmallPhaseDichotomy

/-- The shortcut step `T`: `T (2m) = m`, `T (2m+1) = 3m+2`. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * (n / 2) + 2

/-- `SmallAt b i` says the `i`-th shortcut iterate first reaches the
decisive factor: `196609 * T^[i] b ≤ b` (the 3-adic clock `3^17 = 129140163`,
with effective coefficient `196609`). Staged from `n-10752d1086` (the
queue-blocked draft of @ryansandford for part `lean-ad2fa7ec5a8d`); the
entry formula below is an explicit hypothesis, and minimality of the
clocks 78/80/81, bad-`L` unboundedness and the universal `sharp20`
statement are not proved here. -/
def SmallAt (b i : ℕ) : Prop := 196609 * T^[i] b ≤ b

theorem T_even {n : ℕ} (h : n % 2 = 0) : T n = n / 2 := by simp [T, h]

theorem T_odd {n : ℕ} (h : n % 2 ≠ 0) : T n = 3 * (n / 2) + 2 := by simp [T, h]

/-- One two-step of the universal odd word:
`T^[2] (1 + 3^i * 2^(s+2) * u) = 1 + 3^(i+1) * 2^s * u` for all `i s u`. -/
theorem two_step (i s u : ℕ) :
    T^[2] (1 + 3 ^ i * 2 ^ (s + 2) * u) = 1 + 3 ^ (i + 1) * 2 ^ s * u := by
  have hpow2 : (2 : ℕ) ^ (s + 2) = 4 * 2 ^ s := by rw [pow_add]; ring
  have hpow1 : (2 : ℕ) ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ]; ring
  have hx : 1 + 3 ^ i * 2 ^ (s + 2) * u = 2 * (3 ^ i * 2 ^ (s + 1) * u) + 1 := by
    rw [hpow2, hpow1]; ring
  have hTx : T (1 + 3 ^ i * 2 ^ (s + 2) * u) = 3 * (3 ^ i * 2 ^ (s + 1) * u) + 2 := by
    rw [T_odd (by rw [hx]; omega : (1 + 3 ^ i * 2 ^ (s + 2) * u) % 2 ≠ 0), hx]
    omega
  have hX : 3 ^ i * 2 ^ (s + 1) * u = 2 * (3 ^ i * 2 ^ s * u) := by
    rw [hpow1]; ring
  have e3 : 3 ^ (i + 1) * 2 ^ s * u = 3 * (3 ^ i * 2 ^ s * u) := by
    rw [pow_succ]; ring
  have hT2 : T (3 * (3 ^ i * 2 ^ (s + 1) * u) + 2) = 1 + 3 ^ (i + 1) * 2 ^ s * u := by
    have hev : (3 * (3 ^ i * 2 ^ (s + 1) * u) + 2) % 2 = 0 := by
      rw [hX]; omega
    rw [T_even hev, hX, e3]
    omega
  have hiter : T^[2] (1 + 3 ^ i * 2 ^ (s + 2) * u) = T (3 * (3 ^ i * 2 ^ (s + 1) * u) + 2) := by
    show T (T (1 + 3 ^ i * 2 ^ (s + 2) * u)) = _
    rw [hTx]
  rw [hiter, hT2]

/-- The universal normal form: `2i` steps of the entry `1 + 2^(s+2i) * w`
give `1 + 3^i * 2^s * w`. -/
theorem normal_form_aux : ∀ (i s w : ℕ),
    T^[2 * i] (1 + 2 ^ (s + 2 * i) * w) = 1 + 3 ^ i * 2 ^ s * w := by
  intro i
  induction i with
  | zero =>
    intro s w
    simp
  | succ i ih =>
    intro s w
    have step1 : T^[2 * i] (1 + 2 ^ (s + 2 * (i + 1)) * w) = 1 + 3 ^ i * 2 ^ (s + 2) * w := by
      have h := ih (s + 2) w
      have hexp : s + 2 * (i + 1) = s + 2 + 2 * i := by ring
      rw [hexp]
      exact h
    have hsplit : ∀ x : ℕ, T^[2 * (i + 1)] x = T^[2] (T^[2 * i] x) := by
      intro x
      rw [show 2 * (i + 1) = 2 + 2 * i from by ring, Function.iterate_add_apply]
    rw [hsplit, step1]
    exact two_step i s w

/-- Orbit from the explicit entry hypothesis `T^[7] b = 1 + 2^(L-3) * w`:
`T^[7+2i] b = 1 + 3^i * 2^(L-3-2i) * w` whenever `2i ≤ L-3`. -/
theorem orbit_at (b L w i : ℕ) (hentry : T^[7] b = 1 + 2 ^ (L - 3) * w)
    (hi : 2 * i ≤ L - 3) :
    T^[7 + 2 * i] b = 1 + 3 ^ i * 2 ^ (L - 3 - 2 * i) * w := by
  have h := normal_form_aux i (L - 3 - 2 * i) w
  rw [show L - 3 - 2 * i + 2 * i = L - 3 from by omega] at h
  rw [show 7 + 2 * i = 2 * i + 7 from by ring, Function.iterate_add_apply, hentry]
  exact h

theorem odd_three_pow_mul {p w : ℕ} (hw : Odd w) : Odd (3 ^ p * w) := by
  induction p with
  | zero => simpa using hw
  | succ p ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨3 * s + 1, ?_⟩
    have e : 3 ^ (p + 1) * w = 3 * (3 ^ p * w) := by rw [pow_succ']; ring
    rw [e, hs]
    ring

/-- Generic half-endpoint clock: if `T^[i] b = (1 + 3^p * w)/2` with `w` odd,
`27 * b + 2 = 16 * 2^q * w`, and the numeric key
`196609 * 27 * (1 + 3^p) + 4 ≤ 32 * 2^q` holds, then `SmallAt b i`.
(The factor 2 is spent on the halving: `2 * ((1 + 3^p * w)/2) = 1 + 3^p * w`.) -/
theorem smallAt_of_half_endpoint {b w p q i : ℕ} (hw : Odd w)
    (hb : 27 * b + 2 = 16 * 2 ^ q * w)
    (hT : T^[i] b = (1 + 3 ^ p * w) / 2)
    (hkey : 196609 * 27 * (1 + 3 ^ p) + 4 ≤ 32 * 2 ^ q) :
    SmallAt b i := by
  have hw1 : 1 ≤ w := by obtain ⟨k, hk⟩ := hw; omega
  have hodd : Odd (3 ^ p * w) := odd_three_pow_mul hw
  have hev : Even (1 + 3 ^ p * w) := by simpa [add_comm] using hodd.add_one
  have h2 : 2 * ((1 + 3 ^ p * w) / 2) = 1 + 3 ^ p * w := by
    obtain ⟨r, hr⟩ := hev
    rw [hr]
    omega
  unfold SmallAt
  rw [hT]
  have hle : 1 + 3 ^ p * w ≤ (1 + 3 ^ p) * w := by
    have e : (1 + 3 ^ p) * w = w + 3 ^ p * w := by ring
    rw [e]; omega
  have hmain : 196609 * 27 * ((1 + 3 ^ p * w) / 2) * 2 + 4 ≤ 32 * 2 ^ q * w := by
    have e2 : 196609 * 27 * ((1 + 3 ^ p * w) / 2) * 2 = 196609 * 27 * (1 + 3 ^ p * w) := by omega
    rw [e2]
    calc 196609 * 27 * (1 + 3 ^ p * w) + 4
        ≤ 196609 * 27 * ((1 + 3 ^ p) * w) + 4 := by omega
      _ ≤ 196609 * 27 * ((1 + 3 ^ p) * w) + 4 * w := by omega
      _ = (196609 * 27 * (1 + 3 ^ p) + 4) * w := by ring
      _ ≤ (32 * 2 ^ q) * w := mul_le_mul_of_nonneg_right hkey (Nat.zero_le _)
      _ = 32 * 2 ^ q * w := by ring
  have hb2 : 32 * 2 ^ q * w = 2 * (16 * 2 ^ q * w) := by ring
  omega

/-- Clock 78 at `L = 73`: from the entry formula, `T^[77] b = 1 + 3^35 * w`,
one further even step gives `T^[78] b = (1 + 3^35 * w)/2`, and the key
`196609 * 27 * (1 + 3^35) + 4 ≤ 32 * 2^73` closes `SmallAt b 78`. -/
theorem small78_of_entry {b w : ℕ} (hw : Odd w)
    (hb : 27 * b + 2 = 16 * 2 ^ 73 * w)
    (hentry : T^[7] b = 1 + 2 ^ (73 - 3) * w) :
    SmallAt b 78 := by
  refine smallAt_of_half_endpoint (p := 35) hw hb ?_ (by norm_num)
  have horbit : T^[77] b = 1 + 3 ^ 35 * w := by
    have h := orbit_at b 73 w 35 hentry (by norm_num)
    have e1 : 7 + 2 * 35 = 77 := by norm_num
    have e2 : (73 : ℕ) - 3 - 2 * 35 = 0 := by norm_num
    rw [e1, e2] at h
    simpa using h
  calc T^[78] b = T (T^[77] b) := by
        show T^[77 + 1] b = T (T^[77] b)
        rw [Function.iterate_succ_apply']
    _ = T (1 + 3 ^ 35 * w) := by rw [horbit]
    _ = (1 + 3 ^ 35 * w) / 2 := by
        have hodd : Odd (3 ^ 35 * w) := odd_three_pow_mul hw
        have hev : Even (1 + 3 ^ 35 * w) := by simpa [add_comm] using hodd.add_one
        exact T_even (Nat.even_iff.mp hev)

/-- Clock 80 at `L = 75`: from the entry formula, `T^[79] b = 1 + 3^36 * w`,
one further even step gives `T^[80] b = (1 + 3^36 * w)/2`, and the key
`196609 * 27 * (1 + 3^36) + 4 ≤ 32 * 2^75` closes `SmallAt b 80`. -/
theorem small80_of_entry {b w : ℕ} (hw : Odd w)
    (hb : 27 * b + 2 = 16 * 2 ^ 75 * w)
    (hentry : T^[7] b = 1 + 2 ^ (75 - 3) * w) :
    SmallAt b 80 := by
  refine smallAt_of_half_endpoint (p := 36) hw hb ?_ (by norm_num)
  have horbit : T^[79] b = 1 + 3 ^ 36 * w := by
    have h := orbit_at b 75 w 36 hentry (by norm_num)
    have e1 : 7 + 2 * 36 = 79 := by norm_num
    have e2 : (75 : ℕ) - 3 - 2 * 36 = 0 := by norm_num
    rw [e1, e2] at h
    simpa using h
  calc T^[80] b = T (T^[79] b) := by
        show T^[79 + 1] b = T (T^[79] b)
        rw [Function.iterate_succ_apply']
    _ = T (1 + 3 ^ 36 * w) := by rw [horbit]
    _ = (1 + 3 ^ 36 * w) / 2 := by
        have hodd : Odd (3 ^ 36 * w) := odd_three_pow_mul hw
        have hev : Even (1 + 3 ^ 36 * w) := by simpa [add_comm] using hodd.add_one
        exact T_even (Nat.even_iff.mp hev)

/-- Clock 81 at every `L ≥ 77`: from the entry formula at `i = 37`,
`T^[81] b = 1 + 3^37 * 2^(L-77) * w`, and the key
`27 * 196609 * 3^37 + (27 * 196609 + 2) ≤ 16 * 2^77` (margin
`27545190989534634776543`) closes `SmallAt b 81` by monotonicity in
`2^(L-77) * w ≥ 1`. -/
theorem small81_of_entry {b L w : ℕ} (hL : 77 ≤ L) (hw : Odd w)
    (hb : 27 * b + 2 = 16 * 2 ^ L * w)
    (hentry : T^[7] b = 1 + 2 ^ (L - 3) * w) :
    SmallAt b 81 := by
  have hw1 : 1 ≤ w := by obtain ⟨k, hk⟩ := hw; omega
  have hA : 1 ≤ 2 ^ (L - 77) := Nat.one_le_pow _ _ (by norm_num)
  have hAw : 1 ≤ 2 ^ (L - 77) * w := by
    have h := Nat.mul_le_mul hA hw1
    simpa using h
  have hkey : 27 * 196609 * 3 ^ 37 + (27 * 196609 + 2) ≤ 16 * 2 ^ 77 := by norm_num
  have hpow : (2 : ℕ) ^ 77 * 2 ^ (L - 77) = 2 ^ L := by
    rw [← pow_add]
    congr 1
    omega
  have horbit : T^[81] b = 1 + 3 ^ 37 * 2 ^ (L - 77) * w := by
    have h := orbit_at b L w 37 hentry (by omega)
    have e1 : 7 + 2 * 37 = 81 := by norm_num
    have e2 : L - 3 - 2 * 37 = L - 77 := by omega
    rw [e1, e2] at h
    exact h
  unfold SmallAt
  rw [horbit]
  have hle2 : (27 * 196609 + 2) ≤ (27 * 196609 + 2) * (2 ^ (L - 77) * w) := by
    calc (27 * 196609 + 2) = (27 * 196609 + 2) * 1 := (mul_one _).symm
      _ ≤ (27 * 196609 + 2) * (2 ^ (L - 77) * w) :=
          mul_le_mul_of_nonneg_left hAw (Nat.zero_le _)
  have hmain : 27 * (196609 * (1 + 3 ^ 37 * 2 ^ (L - 77) * w)) + 2 ≤ 16 * 2 ^ L * w := by
    calc 27 * (196609 * (1 + 3 ^ 37 * 2 ^ (L - 77) * w)) + 2
        = (27 * 196609 * 3 ^ 37) * (2 ^ (L - 77) * w) + (27 * 196609 + 2) := by ring
      _ ≤ (27 * 196609 * 3 ^ 37) * (2 ^ (L - 77) * w)
            + (27 * 196609 + 2) * (2 ^ (L - 77) * w) := by omega
      _ = (27 * 196609 * 3 ^ 37 + (27 * 196609 + 2)) * (2 ^ (L - 77) * w) := by ring
      _ ≤ (16 * 2 ^ 77) * (2 ^ (L - 77) * w) :=
          mul_le_mul_of_nonneg_right hkey (Nat.zero_le _)
      _ = 16 * 2 ^ L * w := by rw [← hpow]; ring
  omega

end CollatzConjecture.SmallPhaseDichotomy

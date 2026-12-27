import Mathlib

/-!
# Paid reverse exit after any finite shortcut prefix (n-e97a743b04)

`T` is the shortcut map. For a prefix of length `L` with `2^L T^[L] v = 3^o v + C`,
the refinement `T^[L] v + 1 = 2^k t` (`t` odd) and `3^k t + 2^ℓ ≡ 1 (mod 2^(ℓ+7))`,
with `k ≥ 4`, `ℓ % 54 = 24` and `3^k (3^o + C + 2^L) ≤ 2^(L+k+ℓ)`, the endpoint
`E = T^[L+k+ℓ] v` satisfies `E < v`, `E + 1 = 9 c`, `c % 9 = 1` and `128 ∣ c`.
The refinement is stable under `v ↦ v + 2^(L+k+ℓ+7) j` whenever the prefix identity holds
on the whole dyadic class, and every odd-modulus class meets it in arbitrarily large lifts.
The comparison application (`Free` at the original parent, face-128 interval) is not used here.
-/

namespace ReverseExitPrefixExtension

def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem odd_run (k t : ℕ) :
    T^[k] (2 ^ k * t - 1) = 3 ^ k * t - 1 := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h1 : T (2 ^ (k + 1) * t - 1) = 2 ^ k * (3 * t) - 1 := by
      rw [show 2 ^ (k + 1) * t = 2 * (2 ^ k * t) by ring,
        show 2 ^ k * (3 * t) = 3 * (2 ^ k * t) by ring]
      generalize 2 ^ k * t = y
      unfold T; split_ifs <;> omega
    rw [h1, ih (3 * t)]
    ring_nf

theorem halve_run (l E : ℕ) : T^[l] (2 ^ l * E) = E := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    have : T (2 ^ (l + 1) * E) = 2 ^ l * E := by
      rw [show 2 ^ (l + 1) * E = 2 * (2 ^ l * E) by ring]
      generalize 2 ^ l * E = z
      unfold T; split_ifs <;> omega
    rw [this, ih]

theorem pow_two_mod81 (l : ℕ) (hl : l % 54 = 24) : (8 * 2 ^ l) % 81 = 80 := by
  obtain ⟨q, rfl⟩ : ∃ q, l = 54 * q + 24 := ⟨l / 54, by omega⟩
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.mul_mod (_ ^ q), Nat.pow_mod]
  norm_num

/-- The pointwise endpoint theorem. -/
theorem endpoint {L o C k l t v : ℕ}
    (prefix_eq : 2 ^ L * T^[L] v = 3 ^ o * v + C)
    (split : T^[L] v + 1 = 2 ^ k * t) (ht : t % 2 = 1)
    (hk : 4 ≤ k) (hl : l % 54 = 24)
    (cong : (3 ^ k * t + 2 ^ l) % 2 ^ (l + 7) = 1)
    (price : 3 ^ k * (3 ^ o + C + 2 ^ L) ≤ 2 ^ (L + k + l)) (hv : 0 < v) :
    T^[L + k + l] v < v ∧ ∃ c, T^[L + k + l] v + 1 = 9 * c ∧ c % 9 = 1 ∧ 128 ∣ c := by
  have tpos : 0 < t := by omega
  have big : 1 ≤ 3 ^ k * t := Nat.one_le_iff_ne_zero.mpr (by positivity)
  -- `3^k t - 1` is divisible by `2^l`, with cofactor `E ≡ -1 (mod 128)`.
  have pl : (2:ℕ) ^ (l + 7) = 2 ^ l * 128 := by rw [pow_add]; norm_num
  obtain ⟨E, hE, hE128⟩ : ∃ E, 3 ^ k * t - 1 = 2 ^ l * E ∧ (E + 1) % 128 = 0 := by
    have dm := Nat.div_add_mod (3 ^ k * t + 2 ^ l) (2 ^ (l + 7))
    rw [cong, pl] at dm
    set q := (3 ^ k * t + 2 ^ l) / (2 ^ l * 128)
    have hq : 3 ^ k * t + 2 ^ l = 2 ^ l * 128 * q + 1 := by omega
    have p1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    have q1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · rw [h] at hq; omega
      · exact h
    refine ⟨128 * q - 1, ?_, by omega⟩
    rw [Nat.mul_sub_one, ← Nat.mul_assoc]; omega
  have orbit : T^[L + k + l] v = E := by
    rw [show L + k + l = l + (k + L) by ring, Function.iterate_add_apply, Function.iterate_add_apply]
    have : T^[L] v = 2 ^ k * t - 1 := by omega
    rw [this, odd_run k t, hE, halve_run]
  rw [orbit]
  refine ⟨?_, ?_⟩
  · -- affine identity: 2^(L+k+l) E + 2^(L+k) = 3^k (3^o v + C + 2^L)
    have aff : 2 ^ (L + k + l) * E + 2 ^ (L + k) = 3 ^ k * (3 ^ o * v + C + 2 ^ L) := by
      have e1 : 2 ^ L * (2 ^ k * t) = 3 ^ o * v + C + 2 ^ L := by rw [← split, Nat.mul_add, prefix_eq, Nat.mul_one]
      have e2 : 2 ^ l * E + 1 = 3 ^ k * t := by omega
      calc 2 ^ (L + k + l) * E + 2 ^ (L + k) = 2 ^ (L + k) * (2 ^ l * E + 1) := by ring
        _ = 3 ^ k * (2 ^ L * (2 ^ k * t)) := by rw [e2]; ring
        _ = _ := by rw [e1]
    have hb : 3 ^ k * (3 ^ o * v + C + 2 ^ L) ≤ 2 ^ (L + k + l) * v := by
      calc 3 ^ k * (3 ^ o * v + C + 2 ^ L) ≤ 3 ^ k * ((3 ^ o + C + 2 ^ L) * v) := by
            apply Nat.mul_le_mul_left
            have e : (3 ^ o + C + 2 ^ L) * v = 3 ^ o * v + C * v + 2 ^ L * v := by ring
            have := Nat.le_mul_of_pos_right C hv
            have := Nat.le_mul_of_pos_right (2 ^ L) hv
            omega
        _ = 3 ^ k * (3 ^ o + C + 2 ^ L) * v := by ring
        _ ≤ 2 ^ (L + k + l) * v := Nat.mul_le_mul_right _ price
    have hp : 0 < 2 ^ (L + k) := by positivity
    by_contra hcon
    push Not at hcon
    have := Nat.mul_le_mul_left (2 ^ (L + k + l)) hcon
    omega
  · -- residue mod 81: 2^l E = 3^k t - 1 ≡ -1 (mod 81), so E ≡ 8
    have m81 : (2 ^ l * E) % 81 = 80 := by
      have d : 81 ∣ 3 ^ k := by
        have := pow_dvd_pow 3 hk; norm_num at this; exact this
      obtain ⟨u, hu⟩ := d
      have ut : 1 ≤ u * t := by rw [hu] at big; nlinarith
      rw [← hE, hu, Nat.mul_assoc]; omega
    have p := pow_two_mod81 l hl
    have E8 : E % 81 = 8 := by
      have h : (8 * (2 ^ l * E)) % 81 = (80 * E) % 81 := by
        rw [← Nat.mul_assoc, Nat.mul_mod, p]
        conv_rhs => rw [Nat.mul_mod]
      rw [Nat.mul_mod, m81] at h
      norm_num at h
      omega
    obtain ⟨a, ha⟩ : ∃ a, E = 81 * a + 8 := ⟨E / 81, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, E + 1 = 128 * b := ⟨(E + 1) / 128, by omega⟩
    refine ⟨9 * a + 1, by rw [ha]; ring, by simp [Nat.add_mod], ?_⟩
    have h9 : 128 ∣ 9 * (9 * a + 1) := ⟨b, by rw [← hb, ha]; ring⟩
    exact Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) h9

/-- The refinement is stable along the dyadic class `v + 2^(L+k+l+7) j`, provided the prefix
identity holds on every point of that class. -/
theorem stable {L o C k l t v j : ℕ}
    (prefix_eq : 2 ^ L * T^[L] v = 3 ^ o * v + C)
    (prefix_eq' : 2 ^ L * T^[L] (v + 2 ^ (L + k + l + 7) * j) =
      3 ^ o * (v + 2 ^ (L + k + l + 7) * j) + C)
    (split : T^[L] v + 1 = 2 ^ k * t) (ht : t % 2 = 1)
    (cong : (3 ^ k * t + 2 ^ l) % 2 ^ (l + 7) = 1) :
    ∃ t', T^[L] (v + 2 ^ (L + k + l + 7) * j) + 1 = 2 ^ k * t' ∧ t' % 2 = 1 ∧
      (3 ^ k * t' + 2 ^ l) % 2 ^ (l + 7) = 1 := by
  set N := 2 ^ (L + k + l + 7) * j
  have hL : 0 < 2 ^ L := by positivity
  have x' : T^[L] (v + N) = T^[L] v + 3 ^ o * (2 ^ (k + l + 7) * j) := by
    apply Nat.eq_of_mul_eq_mul_left hL
    rw [prefix_eq', Nat.mul_add (2 ^ L), prefix_eq]
    simp only [N, pow_add]; ring
  refine ⟨t + 3 ^ o * (2 ^ (l + 7) * j), ?_, ?_, ?_⟩
  · rw [x', add_right_comm, split, show k + l + 7 = k + (l + 7) by ring, pow_add]; ring
  · rw [Nat.add_mod, show 2 ^ (l + 7) = 2 * 2 ^ (l + 6) by rw [pow_succ]; ring]
    simp [Nat.mul_mod, ht]
  · rw [show 3 ^ k * (t + 3 ^ o * (2 ^ (l + 7) * j)) + 2 ^ l
        = (3 ^ k * t + 2 ^ l) + 2 ^ (l + 7) * (3 ^ k * 3 ^ o * j) by ring]
    rw [Nat.add_mul_mod_self_left, cong]

/-- Arbitrarily large lifts in any odd-modulus class: for odd `M`, any `a`, `v`, `N` and bound `B`
there is `j` with `B < v + 2^N j` and `v + 2^N j ≡ a (mod M)`. -/
theorem large_lift (M a v N B : ℕ) (hM : M % 2 = 1) :
    ∃ j, B < v + 2 ^ N * j ∧ (v + 2 ^ N * j) % M = a % M := by
  have cop : Nat.Coprime (2 ^ N) M :=
    Nat.Coprime.pow_left _ ((Nat.coprime_two_left).mpr (Nat.odd_iff.mpr hM))
  let k := (Nat.chineseRemainder cop v a : ℕ)
  have hk1 : k % 2 ^ N = v % 2 ^ N := (Nat.chineseRemainder cop v a).2.1
  have hk2 : k % M = a % M := (Nat.chineseRemainder cop v a).2.2
  set w := k + 2 ^ N * M * (B + v + 1) with hw
  have hpos : 0 < 2 ^ N * M := Nat.mul_pos (by positivity) (by omega)
  have wv : v + B < w := by
    have : B + v + 1 ≤ 2 ^ N * M * (B + v + 1) := Nat.le_mul_of_pos_left _ hpos
    omega
  have w1 : w % 2 ^ N = v % 2 ^ N := by
    rw [hw, Nat.mul_assoc, Nat.add_mul_mod_self_left, hk1]
  have w2 : w % M = a % M := by
    rw [hw, Nat.mul_comm (2 ^ N) M, Nat.mul_assoc, Nat.add_mul_mod_self_left, hk2]
  have dvd : 2 ^ N ∣ w - v := (Nat.modEq_iff_dvd' (by omega)).mp w1.symm
  obtain ⟨j, hj⟩ := dvd
  refine ⟨j, by omega, ?_⟩
  rw [show v + 2 ^ N * j = w by omega, w2]

/-- Combined: every point of the refined dyadic class (where the prefix identity holds) has the
paid reverse exit, and the class meets every odd-modulus residue in arbitrarily large lifts.
In particular this applies to `v ≡ 199 (mod 3^17)`. -/
theorem extension {L o C k l t v : ℕ}
    (prefix_all : ∀ j, 2 ^ L * T^[L] (v + 2 ^ (L + k + l + 7) * j) =
      3 ^ o * (v + 2 ^ (L + k + l + 7) * j) + C)
    (split : T^[L] v + 1 = 2 ^ k * t) (ht : t % 2 = 1)
    (hk : 4 ≤ k) (hl : l % 54 = 24)
    (cong : (3 ^ k * t + 2 ^ l) % 2 ^ (l + 7) = 1)
    (price : 3 ^ k * (3 ^ o + C + 2 ^ L) ≤ 2 ^ (L + k + l))
    (M a B : ℕ) (hM : M % 2 = 1) :
    ∃ w, B < w ∧ w % M = a % M ∧ w % 2 ^ (L + k + l + 7) = v % 2 ^ (L + k + l + 7) ∧
      T^[L + k + l] w < w ∧ ∃ c, T^[L + k + l] w + 1 = 9 * c ∧ c % 9 = 1 ∧ 128 ∣ c := by
  obtain ⟨j, hB, hM'⟩ := large_lift M a v (L + k + l + 7) B hM
  have p0 := prefix_all 0
  simp only [Nat.mul_zero, Nat.add_zero] at p0
  obtain ⟨t', s', o', c'⟩ := stable p0 (prefix_all j) split ht cong
  refine ⟨_, hB, hM', by simp [Nat.add_mul_mod_self_left], ?_⟩
  exact endpoint (prefix_all j) s' o' hk hl c' price (by omega)

theorem at_199 {L o C k l t v : ℕ}
    (prefix_all : ∀ j, 2 ^ L * T^[L] (v + 2 ^ (L + k + l + 7) * j) =
      3 ^ o * (v + 2 ^ (L + k + l + 7) * j) + C)
    (split : T^[L] v + 1 = 2 ^ k * t) (ht : t % 2 = 1)
    (hk : 4 ≤ k) (hl : l % 54 = 24)
    (cong : (3 ^ k * t + 2 ^ l) % 2 ^ (l + 7) = 1)
    (price : 3 ^ k * (3 ^ o + C + 2 ^ L) ≤ 2 ^ (L + k + l)) (B : ℕ) :
    ∃ w, B < w ∧ w % 3 ^ 17 = 199 ∧ w % 2 ^ (L + k + l + 7) = v % 2 ^ (L + k + l + 7) ∧
      T^[L + k + l] w < w ∧ ∃ c, T^[L + k + l] w + 1 = 9 * c ∧ c % 9 = 1 ∧ 128 ∣ c :=
  extension prefix_all split ht hk hl cong price (3 ^ 17) 199 B (by norm_num)

#print axioms endpoint
#print axioms stable
#print axioms large_lift
#print axioms extension
#print axioms at_199

end ReverseExitPrefixExtension

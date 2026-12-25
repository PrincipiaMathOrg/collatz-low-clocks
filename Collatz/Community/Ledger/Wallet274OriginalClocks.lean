import Collatz.Community.Ledger.ParityWordBitFixing

/-!
# The 274-bit `K + 499` additive original certificate (lean-8f99ac0e2ec9)

Source: n-f935387eca, n-ccf6b37114 (part lean-8f99ac0e2ec9). Shortcut map
`T x = if x even then x / 2 else (3x + 1) / 2` (`shortcutStep`).

`V0` is the 274-bit odd seed. Kernel-checked (`decide +kernel`, no `native_decide`):

1. at `K = 240` the lower pair `1 + 3^40 V0`, `1 + 3^82 V0` meet at step `168`, the upper pair
   `3^83 V0 - 1`, `3^239 V0 - 1` meet at step `274` (first meeting times, `lower_first`,
   `upper_first`), with the slopes `3^94, 3^52` (lower, 168 steps) and `3^168, 3^12`
   (upper, 274 steps);
2. a length-`k` parity word is determined by (and determines) the start modulo `2^k`
   (`modEq_iff_parity`), and `3^(2^272) ≡ 1 [MOD 2^274]` (`three_pow_272`);
3. the class theorem: for `K ≡ 240 [MOD 2^273]` and `V ≡ V0 [MOD 2^274]` both pairs meet
   (`lower_class` at step 168, `upper_class` at step 274, `lower_class_274` at step 274).

Nothing here concerns a price beyond the Kelvin cap557 or either callback; those stay open.
-/

namespace CollatzConjecture.Wallet274OriginalClocks

open CollatzConjecture

set_option exponentiation.threshold 400

/-- The 274-bit odd seed of the certificate. -/
def V0 : ℕ :=
  24930329364203773835949440194638740476550030348557559335236821877841837330077473339

theorem V0_lt : V0 < 2 ^ 274 := by unfold V0; norm_num

theorem V0_pos : 0 < V0 := by unfold V0; norm_num

theorem V0_odd : V0 % 2 = 1 := by unfold V0; norm_num

/-! ## (1) The certificate at `K = 240` -/

theorem lower_merge :
    shortcutStep^[168] (1 + 3 ^ 40 * V0) = shortcutStep^[168] (1 + 3 ^ 82 * V0) := by
  decide +kernel

theorem lower_first :
    shortcutStep^[167] (1 + 3 ^ 40 * V0) ≠ shortcutStep^[167] (1 + 3 ^ 82 * V0) := by
  decide +kernel

theorem upper_merge :
    shortcutStep^[274] (3 ^ 83 * V0 - 1) = shortcutStep^[274] (3 ^ 239 * V0 - 1) := by
  decide +kernel

theorem upper_first :
    shortcutStep^[273] (3 ^ 83 * V0 - 1) ≠ shortcutStep^[273] (3 ^ 239 * V0 - 1) := by
  decide +kernel

/-- The slope of a `k`-step word read off one shifted orbit. -/
theorem slope_of (k r m : ℕ)
    (h : shortcutStep^[k] (r + 2 ^ k * 1) = shortcutStep^[k] r + 3 ^ m) :
    3 ^ shortcutOddCount k r = 3 ^ m := by
  have h2 := (shortcutIterate_add_two_pow_mul k r 1).symm.trans h
  rw [Nat.mul_one] at h2
  exact Nat.add_left_cancel h2

theorem slope_lower_a : 3 ^ shortcutOddCount 168 (1 + 3 ^ 40 * V0) = 3 ^ 94 :=
  slope_of 168 _ 94 (by decide +kernel)

theorem slope_lower_b : 3 ^ shortcutOddCount 168 (1 + 3 ^ 82 * V0) = 3 ^ 52 :=
  slope_of 168 _ 52 (by decide +kernel)

theorem slope_upper_c : 3 ^ shortcutOddCount 274 (3 ^ 83 * V0 - 1) = 3 ^ 168 :=
  slope_of 274 _ 168 (by decide +kernel)

theorem slope_upper_d : 3 ^ shortcutOddCount 274 (3 ^ 239 * V0 - 1) = 3 ^ 12 :=
  slope_of 274 _ 12 (by decide +kernel)

/-- Read an odd count off its power of three. -/
theorem oddCount_of (k r m : ℕ) (h : 3 ^ shortcutOddCount k r = 3 ^ m) :
    shortcutOddCount k r = m :=
  Nat.pow_right_injective (by norm_num : 2 ≤ 3) h

theorem oddCount_lower_a : shortcutOddCount 168 (1 + 3 ^ 40 * V0) = 94 :=
  oddCount_of 168 (1 + 3 ^ 40 * V0) 94 slope_lower_a

theorem oddCount_lower_b : shortcutOddCount 168 (1 + 3 ^ 82 * V0) = 52 :=
  oddCount_of 168 (1 + 3 ^ 82 * V0) 52 slope_lower_b

theorem oddCount_upper_c : shortcutOddCount 274 (3 ^ 83 * V0 - 1) = 168 :=
  oddCount_of 274 (3 ^ 83 * V0 - 1) 168 slope_upper_c

theorem oddCount_upper_d : shortcutOddCount 274 (3 ^ 239 * V0 - 1) = 12 :=
  oddCount_of 274 (3 ^ 239 * V0 - 1) 12 slope_upper_d

/-! ## (2) Word determination and the order of `3` modulo `2^274` -/

/-- Congruence modulo `2^k` fixes the first `k` parities. -/
theorem parity_of_modEq (k : ℕ) {a b : ℕ} (h : a ≡ b [MOD 2 ^ k]) (i : ℕ) (hi : i < k) :
    shortcutStep^[i] a % 2 = shortcutStep^[i] b % 2 := by
  have key : ∀ x y : ℕ, x ≤ y → x ≡ y [MOD 2 ^ k] →
      shortcutStep^[i] x % 2 = shortcutStep^[i] y % 2 := by
    intro x y hxy hm
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hxy).mp hm
    have hy : y = x + 2 ^ i * (2 ^ (k - i) * t) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi.le]
      generalize 2 ^ k * t = M at ht ⊢
      omega
    rw [hy, shortcutIterate_add_two_pow_mul]
    obtain ⟨c, hc⟩ : 2 ∣ 2 ^ (k - i) := dvd_pow_self 2 (by omega)
    rw [hc]
    have e : ∀ A B : ℕ, (B + A * (2 * c * t)) % 2 = B % 2 := fun A B => by
      rw [show A * (2 * c * t) = 2 * (A * c * t) by ring, Nat.add_mul_mod_self_left]
    exact (e _ _).symm
  rcases le_total a b with hab | hab
  · exact key a b hab h
  · exact (key b a hab h.symm).symm

/-- A length-`k` parity word and the start modulo `2^k` determine each other. -/
theorem modEq_iff_parity (k a b : ℕ) :
    a ≡ b [MOD 2 ^ k] ↔ ∀ i < k, shortcutStep^[i] a % 2 = shortcutStep^[i] b % 2 :=
  ⟨fun h i hi => parity_of_modEq k h i hi, fun h =>
    ParityWordBitFixing.modEq_of_parity k a b (fun i hi => by
      rw [Nat.even_iff, Nat.even_iff, h i hi])⟩

/-- The length-274 word is determined by the start modulo `2^274`. -/
theorem word274_determined (a b : ℕ) (h : a % 2 ^ 274 = b % 2 ^ 274) (i : ℕ) (hi : i < 274) :
    shortcutStep^[i] a % 2 = shortcutStep^[i] b % 2 :=
  parity_of_modEq 274 h i hi

theorem three_pow_two_pow_succ (k : ℕ) : ∃ m, 3 ^ 2 ^ (k + 1) = 2 ^ (k + 3) * m + 1 := by
  induction k with
  | zero => exact ⟨1, by norm_num⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + 2 ^ (k + 2) * m ^ 2, ?_⟩
    rw [pow_succ 2 (k + 1), pow_mul, hm]
    ring

theorem three_pow_two_pow (n : ℕ) (hn : 1 ≤ n) : 3 ^ 2 ^ n ≡ 1 [MOD 2 ^ (n + 2)] := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, hm⟩ := three_pow_two_pow_succ k
  rw [show k + 1 + 2 = k + 3 by ring]
  show 3 ^ 2 ^ (k + 1) % 2 ^ (k + 3) = 1 % 2 ^ (k + 3)
  rw [hm, Nat.add_comm, Nat.add_mul_mod_self_left]

/-- `3^(2^272) ≡ 1 [MOD 2^274]`. -/
theorem three_pow_272 : 3 ^ 2 ^ 272 ≡ 1 [MOD 2 ^ 274] :=
  three_pow_two_pow 272 (by norm_num)

/-! ## (3) The class theorem -/

/-- Moving the exponent by a multiple of `2^272` and the seed within its class mod `2^274`. -/
theorem shift (s Q V : ℕ) (hQ : 2 ^ 272 ∣ Q) (hV : V % 2 ^ 274 = V0) :
    ∃ t, 3 ^ (s + Q) * V = 3 ^ s * V0 + 2 ^ 274 * t := by
  obtain ⟨q, rfl⟩ := hQ
  have h1 : 3 ^ (2 ^ 272 * q) ≡ 1 [MOD 2 ^ 274] := by
    rw [pow_mul]
    have := three_pow_272.pow q
    rwa [one_pow] at this
  have h2 : V0 ≡ V [MOD 2 ^ 274] := by
    show V0 % 2 ^ 274 = V % 2 ^ 274
    rw [hV]
    exact Nat.mod_eq_of_lt V0_lt
  have hm : 3 ^ s * V0 ≡ 3 ^ (s + 2 ^ 272 * q) * V [MOD 2 ^ 274] := by
    rw [pow_add]
    calc 3 ^ s * V0 = 3 ^ s * 1 * V0 := by rw [Nat.mul_one]
      _ ≡ 3 ^ s * 3 ^ (2 ^ 272 * q) * V [MOD 2 ^ 274] :=
        ((Nat.ModEq.refl _).mul h1.symm).mul h2
  have hle : 3 ^ s * V0 ≤ 3 ^ (s + 2 ^ 272 * q) * V := by
    apply Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
    rw [← hV]
    exact Nat.mod_le _ _
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hm
  refine ⟨t, ?_⟩
  generalize 3 ^ s * V0 = A at hle ht ⊢
  generalize 3 ^ (s + 2 ^ 272 * q) * V = B at hle ht ⊢
  generalize 2 ^ 274 * t = C at ht ⊢
  omega

theorem K_form (K : ℕ) (hK : K % 2 ^ 273 = 240) : ∃ P, 2 ^ 272 ∣ P ∧ K = 240 + 2 * P := by
  have hd := Nat.div_add_mod K (2 ^ 273)
  rw [hK] at hd
  generalize K / 2 ^ 273 = q at hd
  refine ⟨2 ^ 272 * q, dvd_mul_right _ _, ?_⟩
  rw [show (2 : ℕ) ^ 273 = 2 * 2 ^ 272 by norm_num, Nat.mul_assoc] at hd
  generalize 2 ^ 272 * q = P at hd ⊢
  omega

/-- Class theorem, lower pair: for `K ≡ 240 [MOD 2^273]` and `V ≡ V0 [MOD 2^274]`, the pair
`1 + 3^((K-160)/2) V`, `1 + 3^((K-160)/2 + 42) V` meets at step 168. -/
theorem lower_class (K V : ℕ) (hK : K % 2 ^ 273 = 240) (hV : V % 2 ^ 274 = V0) :
    shortcutStep^[168] (1 + 3 ^ ((K - 160) / 2) * V) =
      shortcutStep^[168] (1 + 3 ^ ((K - 160) / 2 + 42) * V) := by
  obtain ⟨P, hP, rfl⟩ := K_form K hK
  rw [show (240 + 2 * P - 160) / 2 = 40 + P by omega]
  obtain ⟨t, ht⟩ := shift 40 P V hP hV
  have ea : 1 + 3 ^ (40 + P) * V = (1 + 3 ^ 40 * V0) + 2 ^ 168 * (2 ^ 106 * t) := by
    rw [ht]; ring
  have eb : 1 + 3 ^ (40 + P + 42) * V = (1 + 3 ^ 82 * V0) + 2 ^ 168 * (2 ^ 106 * (3 ^ 42 * t)) := by
    have : 3 ^ (40 + P + 42) * V = 3 ^ 42 * (3 ^ (40 + P) * V) := by ring
    rw [this, ht]; ring
  rw [ea, eb, shortcutIterate_add_two_pow_mul, shortcutIterate_add_two_pow_mul, slope_lower_a,
    slope_lower_b, lower_merge]
  ring

/-- The lower pair of the class also agrees after 274 steps. -/
theorem lower_class_274 (K V : ℕ) (hK : K % 2 ^ 273 = 240) (hV : V % 2 ^ 274 = V0) :
    shortcutStep^[274] (1 + 3 ^ ((K - 160) / 2) * V) =
      shortcutStep^[274] (1 + 3 ^ ((K - 160) / 2 + 42) * V) := by
  rw [show 274 = 106 + 168 by norm_num, Function.iterate_add_apply,
    Function.iterate_add_apply, lower_class K V hK hV]

/-- Class theorem, upper pair: for `K ≡ 240 [MOD 2^273]` and `V ≡ V0 [MOD 2^274]`, the pair
`3^(K-157) V - 1`, `3^(K-1) V - 1` meets at step 274. -/
theorem upper_class (K V : ℕ) (hK : K % 2 ^ 273 = 240) (hV : V % 2 ^ 274 = V0) :
    shortcutStep^[274] (3 ^ (K - 157) * V - 1) = shortcutStep^[274] (3 ^ (K - 1) * V - 1) := by
  obtain ⟨P, hP, rfl⟩ := K_form K hK
  rw [show 240 + 2 * P - 157 = 83 + 2 * P by omega,
    show 240 + 2 * P - 1 = 83 + 2 * P + 156 by omega]
  obtain ⟨t, ht⟩ := shift 83 (2 * P) V (dvd_mul_of_dvd_right hP 2) hV
  have h0 : 0 < 3 ^ 83 * V0 := Nat.mul_pos (by positivity) V0_pos
  have h0' : 0 < 3 ^ 239 * V0 := Nat.mul_pos (by positivity) V0_pos
  have hd : 3 ^ (83 + 2 * P + 156) * V = 3 ^ 239 * V0 + 2 ^ 274 * (3 ^ 156 * t) := by
    have : 3 ^ (83 + 2 * P + 156) * V = 3 ^ 156 * (3 ^ (83 + 2 * P) * V) := by ring
    rw [this, ht]; ring
  have ec : 3 ^ (83 + 2 * P) * V - 1 = (3 ^ 83 * V0 - 1) + 2 ^ 274 * t := by
    rw [ht]
    generalize 3 ^ 83 * V0 = A at h0 ⊢
    generalize 2 ^ 274 * t = C
    omega
  have ed : 3 ^ (83 + 2 * P + 156) * V - 1 = (3 ^ 239 * V0 - 1) + 2 ^ 274 * (3 ^ 156 * t) := by
    rw [hd]
    generalize 3 ^ 239 * V0 = A at h0' ⊢
    generalize 2 ^ 274 * (3 ^ 156 * t) = C
    omega
  rw [ec, ed, shortcutIterate_add_two_pow_mul, shortcutIterate_add_two_pow_mul, slope_upper_c,
    slope_upper_d, upper_merge]
  ring

/-- The class theorem with the part's hypotheses as stated (even `K ≥ 240`, odd `V`); the
evenness, the bound and the oddness follow from the two congruences. -/
theorem class_theorem (K V : ℕ) (_hKe : K % 2 = 0) (_hK240 : 240 ≤ K)
    (hK : K % 2 ^ 273 = 240) (_hVo : V % 2 = 1) (hV : V % 2 ^ 274 = V0) :
    shortcutStep^[274] (1 + 3 ^ ((K - 160) / 2) * V) =
        shortcutStep^[274] (1 + 3 ^ ((K - 160) / 2 + 42) * V) ∧
      shortcutStep^[274] (3 ^ (K - 157) * V - 1) = shortcutStep^[274] (3 ^ (K - 1) * V - 1) :=
  ⟨lower_class_274 K V hK hV, upper_class K V hK hV⟩

end CollatzConjecture.Wallet274OriginalClocks

import Mathlib

/-!
# Disjoint recurrent ternary strips: exact count in a block of `3^(N+9)`

Source: findings note n-77dfb121f4 (recurrent synchronized reversal).  For each `n`,
`v0 n` is the least CRT representative of `2^n v ≡ 531 (mod 729)`, `3^n v ≡ 93 (mod 256)`,
`b0 n = (3^(n+3) v0 n + 49)/256`, and the strip of index `n` is the class `B ≡ b0 n (mod 3^(n+9))`.

* `v0_lt`, `two_pow_mul_v0`, `three_pow_mul_v0`, `v0_unique`, `v0_le`: `v0 n` is the least CRT representative.
* `b0_spec`: `256 * b0 n = 3^(n+3) * v0 n + 49`.
* `strip_valuation`: on the strip, `256 B - 49 = 3^(n+5) u` with `3 ∤ u` (exact `v₃ = n+5`).
* `strip_disjoint`: strips of distinct index are disjoint.
* `strip_card`: the strip `n ≤ N` has exactly `3^(N-n)` members below `3^(N+9)`.
* `stripUnion_card`: for `N ≥ 10` the union over `10 ≤ n ≤ N` has exactly `(3^(N-9) - 1)/2` members
  below `3^(N+9)`.
-/

namespace RecurrentTernaryStrips

/-- Least CRT representative of `2^n v ≡ 531 (mod 729)`, `3^n v ≡ 93 (mod 256)`.
`365 = 2⁻¹ mod 729`, `171 = 3⁻¹ mod 256`; `110080 ≡ (1,0)` and `76545 ≡ (0,1)` mod `(729,256)`. -/
def v0 (n : ℕ) : ℕ := (531 * 365 ^ n * 110080 + 93 * 171 ^ n * 76545) % 186624

/-- The strip base point. -/
def b0 (n : ℕ) : ℕ := (3 ^ (n + 3) * v0 n + 49) / 256

/-- `B` lies in the recurrent strip of index `n`. -/
def InStrip (n B : ℕ) : Prop := B % 3 ^ (n + 9) = b0 n % 3 ^ (n + 9)

theorem v0_lt (n : ℕ) : v0 n < 186624 := Nat.mod_lt _ (by norm_num)

theorem v0_modEq_729 (n : ℕ) : v0 n ≡ 531 * 365 ^ n [MOD 729] := by
  have h1 : v0 n ≡ 531 * 365 ^ n * 110080 + 93 * 171 ^ n * 76545 [MOD 729] :=
    (Nat.mod_modEq _ 186624).of_dvd (by norm_num)
  have hA : (110080 : ℕ) ≡ 1 [MOD 729] := by norm_num [Nat.ModEq]
  have hB : (76545 : ℕ) ≡ 0 [MOD 729] := by norm_num [Nat.ModEq]
  have h2 : 531 * 365 ^ n * 110080 + 93 * 171 ^ n * 76545
      ≡ 531 * 365 ^ n * 1 + 93 * 171 ^ n * 0 [MOD 729] :=
    (hA.mul_left _).add (hB.mul_left _)
  have e : 531 * 365 ^ n * 1 + 93 * 171 ^ n * 0 = 531 * 365 ^ n := by ring
  rw [e] at h2
  exact h1.trans h2

theorem v0_modEq_256 (n : ℕ) : v0 n ≡ 93 * 171 ^ n [MOD 256] := by
  have h1 : v0 n ≡ 531 * 365 ^ n * 110080 + 93 * 171 ^ n * 76545 [MOD 256] :=
    (Nat.mod_modEq _ 186624).of_dvd (by norm_num)
  have hA : (110080 : ℕ) ≡ 0 [MOD 256] := by norm_num [Nat.ModEq]
  have hB : (76545 : ℕ) ≡ 1 [MOD 256] := by norm_num [Nat.ModEq]
  have h2 : 531 * 365 ^ n * 110080 + 93 * 171 ^ n * 76545
      ≡ 531 * 365 ^ n * 0 + 93 * 171 ^ n * 1 [MOD 256] :=
    (hA.mul_left _).add (hB.mul_left _)
  have e : 531 * 365 ^ n * 0 + 93 * 171 ^ n * 1 = 93 * 171 ^ n := by ring
  rw [e] at h2
  exact h1.trans h2

theorem two_pow_mul_v0 (n : ℕ) : 2 ^ n * v0 n ≡ 531 [MOD 729] := by
  have h1 : 2 ^ n * v0 n ≡ 2 ^ n * (531 * 365 ^ n) [MOD 729] := (v0_modEq_729 n).mul_left _
  have e : 2 ^ n * (531 * 365 ^ n) = 531 * 730 ^ n := by
    rw [show (730 : ℕ) = 2 * 365 by norm_num, mul_pow]; ring
  have h730 : (730 : ℕ) ≡ 1 [MOD 729] := by norm_num [Nat.ModEq]
  have h2 : 531 * 730 ^ n ≡ 531 * 1 ^ n [MOD 729] := (h730.pow n).mul_left _
  rw [e] at h1
  have e2 : 531 * 1 ^ n = 531 := by rw [one_pow, mul_one]
  rw [e2] at h2
  exact h1.trans h2

theorem three_pow_mul_v0 (n : ℕ) : 3 ^ n * v0 n ≡ 93 [MOD 256] := by
  have h1 : 3 ^ n * v0 n ≡ 3 ^ n * (93 * 171 ^ n) [MOD 256] := (v0_modEq_256 n).mul_left _
  have e : 3 ^ n * (93 * 171 ^ n) = 93 * 513 ^ n := by
    rw [show (513 : ℕ) = 3 * 171 by norm_num, mul_pow]; ring
  have h513 : (513 : ℕ) ≡ 1 [MOD 256] := by norm_num [Nat.ModEq]
  have h2 : 93 * 513 ^ n ≡ 93 * 1 ^ n [MOD 256] := (h513.pow n).mul_left _
  rw [e] at h1
  have e2 : 93 * 1 ^ n = 93 := by rw [one_pow, mul_one]
  rw [e2] at h2
  exact h1.trans h2

/-- Any solution of the two congruences agrees with `v0 n` modulo `729 * 256 = 186624`. -/
theorem v0_unique (n v : ℕ) (h1 : 2 ^ n * v ≡ 531 [MOD 729]) (h2 : 3 ^ n * v ≡ 93 [MOD 256]) :
    v ≡ v0 n [MOD 186624] := by
  have c1 : Nat.gcd 729 (2 ^ n) = 1 := Nat.Coprime.pow_right n (by norm_num)
  have c2 : Nat.gcd 256 (3 ^ n) = 1 := Nat.Coprime.pow_right n (by norm_num)
  have a1 : v ≡ v0 n [MOD 729] :=
    Nat.ModEq.cancel_left_of_coprime c1 (h1.trans (two_pow_mul_v0 n).symm)
  have a2 : v ≡ v0 n [MOD 256] :=
    Nat.ModEq.cancel_left_of_coprime c2 (h2.trans (three_pow_mul_v0 n).symm)
  have hc : Nat.Coprime 729 256 := by norm_num
  have h := (Nat.modEq_and_modEq_iff_modEq_mul hc).1 ⟨a1, a2⟩
  have e : 729 * 256 = 186624 := by norm_num
  rw [e] at h
  exact h

/-- `v0 n` is the least natural solution of the two congruences. -/
theorem v0_le (n v : ℕ) (h1 : 2 ^ n * v ≡ 531 [MOD 729]) (h2 : 3 ^ n * v ≡ 93 [MOD 256]) :
    v0 n ≤ v := by
  have h : v % 186624 = v0 n % 186624 := v0_unique n v h1 h2
  rw [Nat.mod_eq_of_lt (v0_lt n)] at h
  rw [← h]
  exact Nat.mod_le _ _

theorem b0_spec (n : ℕ) : 256 * b0 n = 3 ^ (n + 3) * v0 n + 49 := by
  have h := three_pow_mul_v0 n
  have h2 : 3 ^ (n + 3) * v0 n + 49 = 27 * (3 ^ n * v0 n) + 49 := by ring
  have h3 : 27 * (3 ^ n * v0 n) + 49 ≡ 27 * 93 + 49 [MOD 256] := (h.mul_left 27).add_right 49
  have h4 : (27 * 93 + 49 : ℕ) ≡ 0 [MOD 256] := by norm_num [Nat.ModEq]
  have h5 : 3 ^ (n + 3) * v0 n + 49 ≡ 0 [MOD 256] := by
    rw [h2]; exact h3.trans h4
  have hd : 256 ∣ 3 ^ (n + 3) * v0 n + 49 := (Nat.modEq_zero_iff_dvd).1 h5
  unfold b0
  exact Nat.mul_div_cancel' hd

/-- `v0 n = 9 w` with `3 ∤ w` (because `531 = 9 * 59`). -/
theorem v0_form (n : ℕ) : ∃ w : ℤ, (v0 n : ℤ) = 9 * w ∧ ¬ (3 : ℤ) ∣ w := by
  obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.1 (v0_modEq_729 n)
  push_cast at ht
  refine ⟨59 * 365 ^ n - 81 * t, by linarith, ?_⟩
  intro hd
  have h3 : (3 : ℤ) ∣ 59 * 365 ^ n := by
    have h := dvd_add hd (dvd_mul_right (3 : ℤ) (27 * t))
    have e : (59 * 365 ^ n - 81 * t) + 3 * (27 * t) = (59 * 365 ^ n : ℤ) := by ring
    rw [e] at h
    exact h
  have h4 : (3 : ℕ) ∣ 59 * 365 ^ n := by exact_mod_cast h3
  have hc : Nat.Coprime 3 (59 * 365 ^ n) :=
    Nat.Coprime.mul_right (by norm_num) (Nat.Coprime.pow_right n (by norm_num))
  exact absurd (Nat.Coprime.eq_one_of_dvd hc h4) (by norm_num)

/-- Exact 3-adic valuation on a strip: `256 B - 49 = 3^(n+5) u` with `3 ∤ u`. -/
theorem strip_valuation {n B : ℕ} (h : InStrip n B) :
    ∃ u : ℤ, (256 * (B : ℤ) - 49 = 3 ^ (n + 5) * u) ∧ ¬ (3 : ℤ) ∣ u := by
  have h' : B ≡ b0 n [MOD 3 ^ (n + 9)] := h
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.1 h'
  push_cast at hk
  have hbz : (256 : ℤ) * (b0 n : ℤ) = 3 ^ (n + 3) * (v0 n : ℤ) + 49 := by
    exact_mod_cast b0_spec n
  obtain ⟨w, hw, hw3⟩ := v0_form n
  refine ⟨w - 20736 * k, ?_, ?_⟩
  · linear_combination hbz - 256 * hk + (3 : ℤ) ^ (n + 3) * hw
  · intro hd
    apply hw3
    have h1 := dvd_add hd (dvd_mul_right (3 : ℤ) (6912 * k))
    have e : (w - 20736 * k) + 3 * (6912 * k) = w := by ring
    rw [e] at h1
    exact h1

theorem strip_dvd {n B : ℕ} (h : InStrip n B) : (3 : ℤ) ^ (n + 5) ∣ 256 * (B : ℤ) - 49 := by
  obtain ⟨u, hu, _⟩ := strip_valuation h
  exact ⟨u, hu⟩

theorem strip_not_dvd {n B : ℕ} (h : InStrip n B) :
    ¬ (3 : ℤ) ^ (n + 6) ∣ 256 * (B : ℤ) - 49 := by
  obtain ⟨u, hu, hu3⟩ := strip_valuation h
  intro hd
  apply hu3
  rw [hu, show n + 6 = (n + 5) + 1 by ring, pow_succ] at hd
  exact (mul_dvd_mul_iff_left (pow_ne_zero (n + 5) (by norm_num : (3 : ℤ) ≠ 0))).1 hd

theorem strip_disjoint_lt {n m B : ℕ} (hnm : n < m) (hn : InStrip n B) (hm : InStrip m B) :
    False := by
  have h1 : (3 : ℤ) ^ (n + 6) ∣ (3 : ℤ) ^ (m + 5) := pow_dvd_pow 3 (by omega)
  exact strip_not_dvd hn (dvd_trans h1 (strip_dvd hm))

/-- Strips of distinct index are disjoint. -/
theorem strip_disjoint {n m B : ℕ} (hnm : n ≠ m) (hn : InStrip n B) : ¬ InStrip m B := by
  intro hm
  rcases Nat.lt_or_gt_of_ne hnm with h | h
  · exact strip_disjoint_lt h hn hm
  · exact strip_disjoint_lt h hm hn

/-- A residue class modulo `m` has exactly `k` members below `m * k`. -/
theorem card_mod_class (m k r : ℕ) (hr : r < m) :
    ((Finset.range (m * k)).filter (fun x => x % m = r)).card = k := by
  have hm : 0 < m := by omega
  have himg : (Finset.range (m * k)).filter (fun x => x % m = r)
      = (Finset.range k).image (fun j => r + m * j) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, hxr⟩
      refine ⟨x / m, Nat.div_lt_of_lt_mul hx, ?_⟩
      have h := Nat.mod_add_div x m
      rw [hxr] at h
      exact h
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, ?_⟩
      · calc r + m * j < m + m * j := Nat.add_lt_add_right hr _
          _ = m * (j + 1) := by ring
          _ ≤ m * k := Nat.mul_le_mul_left m hj
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rw [himg, Finset.card_image_of_injective, Finset.card_range]
  intro a b hab
  have hab' : r + m * a = r + m * b := hab
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel hab')

/-- The strip of index `n ≤ N` has exactly `3^(N-n)` members below `3^(N+9)`. -/
theorem strip_card (n N : ℕ) (h : n ≤ N) :
    ((Finset.range (3 ^ (N + 9))).filter
      (fun B => B % 3 ^ (n + 9) = b0 n % 3 ^ (n + 9))).card = 3 ^ (N - n) := by
  have e : 3 ^ (N + 9) = 3 ^ (n + 9) * 3 ^ (N - n) := by
    rw [← pow_add]; congr 1; omega
  rw [e]
  exact card_mod_class _ _ _ (Nat.mod_lt _ (by positivity))

/-- The union of the strips `10 ≤ n ≤ N` inside the block `[0, 3^(N+9))`. -/
def stripUnion (N : ℕ) : Finset ℕ :=
  (Finset.Icc 10 N).biUnion (fun n =>
    (Finset.range (3 ^ (N + 9))).filter (fun B => B % 3 ^ (n + 9) = b0 n % 3 ^ (n + 9)))

theorem mem_stripUnion (N B : ℕ) :
    B ∈ stripUnion N ↔ B < 3 ^ (N + 9) ∧ ∃ n, 10 ≤ n ∧ n ≤ N ∧ InStrip n B := by
  unfold stripUnion InStrip
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨n, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨h3, n, h1, h2, h4⟩
  · rintro ⟨h3, n, h1, h2, h4⟩
    exact ⟨n, ⟨h1, h2⟩, h3, h4⟩

theorem geom_sum (N : ℕ) (hN : 10 ≤ N) :
    2 * (∑ n ∈ Finset.Icc 10 N, 3 ^ (N - n)) + 1 = 3 ^ (N - 9) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero]
    have hs : ∑ n ∈ Finset.Icc 10 N, 3 ^ (N + 1 - n) = 3 * ∑ n ∈ Finset.Icc 10 N, 3 ^ (N - n) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have hle := (Finset.mem_Icc.1 hn).2
      rw [show N + 1 - n = (N - n) + 1 by omega, pow_succ]
      ring
    rw [hs, show N + 1 - 9 = (N - 9) + 1 by omega, pow_succ]
    linarith

/-- **Exact count.** For `N ≥ 10` the (disjoint) union of the strips `10 ≤ n ≤ N` has exactly
`(3^(N-9) - 1)/2` members in the block `[0, 3^(N+9))`. -/
theorem stripUnion_card (N : ℕ) (hN : 10 ≤ N) :
    (stripUnion N).card = (3 ^ (N - 9) - 1) / 2 := by
  have hcard : (stripUnion N).card = ∑ n ∈ Finset.Icc 10 N, 3 ^ (N - n) := by
    unfold stripUnion
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro n hn
      exact strip_card n N (Finset.mem_Icc.1 hn).2
    · intro x _ y _ hxy
      refine Finset.disjoint_left.2 ?_
      intro B hB1 hB2
      exact strip_disjoint hxy (Finset.mem_filter.1 hB1).2 (Finset.mem_filter.1 hB2).2
  have key : ∀ S P : ℕ, 2 * S + 1 = P → S = (P - 1) / 2 := by
    intro S P h; omega
  rw [hcard]
  exact key _ _ (geom_sum N hN)

/-- The union is exactly the set of `B < 3^(N+9)` lying in some strip `10 ≤ n ≤ N`, and each such
`B` lies in exactly one strip. -/
theorem stripUnion_unique_index (N B : ℕ) (hB : B ∈ stripUnion N) :
    ∃! n, 10 ≤ n ∧ n ≤ N ∧ InStrip n B := by
  obtain ⟨_, n, h1, h2, h3⟩ := (mem_stripUnion N B).1 hB
  refine ⟨n, ⟨h1, h2, h3⟩, ?_⟩
  rintro m ⟨_, _, hm⟩
  by_contra hne
  exact strip_disjoint (fun h => hne h.symm) h3 hm

end RecurrentTernaryStrips

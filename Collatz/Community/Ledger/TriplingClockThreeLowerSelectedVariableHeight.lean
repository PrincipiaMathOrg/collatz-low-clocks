import Collatz.Ledger.TriplingRevisedRank

/-! # The variable-height reverse purchase on lower-selected clock-three (1,3)

Setting (part lean-80538e47972d, from n-e9bff09f65): `n >= 29`, `m` positive and odd,
`X = 2^n * m`, `27*u + 7 = 8*X`, `B = 2*u`, `h % 54 = 24`, `3^n <= 2^(n+h)` and the contact
`3^n*m + 2^h = 1 [MOD 2^(h+7)]`.

`exit_form` proves that the `O^n H^h` exit `Y = (3^n*m - 1)/2^h` is `9*c - 1` for a helper
`c` with `c % 9 = 1`, `128 | c`, `0 < c < B` and `38*(c/128) < B`.

`lower_trace` is the reused `u mod 2^32` lower trace: `T^31 B = 3^13*g + 1` with `g = 2^(n-27)*m`,
and `trace_price` prices that endpoint strictly under `B` (the ratio is the constant
`27*3^13/2^31 < 1/38`).

`agreement` derives `P B <-> P (9*B - 1)` for every shortcut-invariant `P`. The rank retention is
kept explicit: `V B = B`, `V d = d` for every positive `d` with `128 | d`, the original
`TriplingAgreementBelowWith V P B`, and the original-B multiplier-38 interval as a hypothesis.
No weight compatibility is needed beyond those four facts.

The three hypothesis-dropping checks are numerical and recorded in the part thread:
dropping `3^n <= 2^(n+h)` (n = 60, h = 24) breaks `c < B`; dropping the contact breaks
`2^h | 3^n*m - 1`, so there is no exit at all; moving `h` to `30` or `32` modulo `54` breaks
`c % 9 = 1` resp. `9 | Y + 1`.
-/

namespace CollatzConjecture.TriplingClockThreeLowerSelectedVariableHeight

open Function

/-- Own restatement of the shortcut map, so that no foreign equation lemma is declared here. -/
private theorem step_eq (x : ℕ) : shortcutStep x = if Even x then x / 2 else (3 * x + 1) / 2 := rfl

private theorem evenStep {x y : ℕ} (h : x = 2 * y) : shortcutStep x = y := by
  rw [step_eq, if_pos (by rw [Nat.even_iff]; omega)]
  omega

private theorem oddStep {x y : ℕ} (h : x = 2 * y + 1) : shortcutStep x = 3 * y + 2 := by
  rw [step_eq, if_neg (by rw [Nat.even_iff]; omega)]
  omega

private theorem it1 (X : ℕ) : shortcutStep^[1] X = shortcutStep X :=
  congrFun (iterate_one shortcutStep) X

private theorem it2 (X : ℕ) : shortcutStep^[2] X = shortcutStep^[1] (shortcutStep X) :=
  iterate_succ_apply _ 1 X

private theorem it3 (X : ℕ) : shortcutStep^[3] X = shortcutStep^[2] (shortcutStep X) :=
  iterate_succ_apply _ 2 X

private theorem it4 (X : ℕ) : shortcutStep^[4] X = shortcutStep^[3] (shortcutStep X) :=
  iterate_succ_apply _ 3 X

private theorem it5 (X : ℕ) : shortcutStep^[5] X = shortcutStep^[4] (shortcutStep X) :=
  iterate_succ_apply _ 4 X

/-- Shortcut invariance transported along a finite orbit. -/
private theorem label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {l x y : ℕ} (h : shortcutStep^[l] x = y) : P x ↔ P y := by
  subst h
  induction l generalizing x with
  | zero => rfl
  | succ l ih => rw [iterate_succ_apply]; exact (hp x).trans ih

/-- `k` halvings of a `2^k` multiple. -/
theorem halvings (k z : ℕ) : shortcutStep^[k] (2 ^ k * z) = z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply, evenStep (y := 2 ^ k * z) (by rw [pow_succ]; ring), ih]

/-- The native odd run `O^k`: it carries `2^k*a - 1` to `3^k*a - 1`. -/
theorem oddRun : ∀ (k a x y : ℕ), x + 1 = 2 ^ k * a → y + 1 = 3 ^ k * a →
    shortcutStep^[k] x = y := by
  intro k
  induction k with
  | zero =>
    intro a x y hx hy
    simp only [pow_zero, one_mul] at hx hy
    simp only [iterate_zero_apply]
    omega
  | succ k ih =>
    intro a x y hx hy
    have hpos : 0 < 2 ^ k * a := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · exfalso; simp only [mul_zero] at hx; omega
      · exact Nat.mul_pos (pow_pos (by norm_num) _) ha
    obtain ⟨w, hw⟩ : ∃ w, 2 ^ k * a = w + 1 := ⟨2 ^ k * a - 1, by omega⟩
    have hx' : x + 1 = 2 * (2 ^ k * a) := by rw [hx, pow_succ]; ring
    rw [hw] at hx'
    rw [iterate_succ_apply, oddStep (y := w) (by omega)]
    refine ih (3 * a) (3 * w + 2) y ?_ ?_
    · rw [show 3 * w + 2 + 1 = 3 * (w + 1) by ring, ← hw]; ring
    · rw [hy, pow_succ]; ring

/-- The crest pairs of the lower trace: two shortcut steps trade `4` for `3` above the `+1`. -/
theorem crest : ∀ (j a : ℕ), shortcutStep^[2 * j] (2 ^ (2 * j) * a + 1) = 3 ^ j * a + 1 := by
  intro j
  induction j with
  | zero => intro a; simp
  | succ j ih =>
    intro a
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, iterate_succ_apply,
      oddStep (y := 2 ^ (2 * j + 1) * a) (by rw [pow_succ]; ring), iterate_succ_apply,
      evenStep (y := 2 ^ (2 * j) * (3 * a) + 1) (by rw [pow_succ]; ring), ih (3 * a), pow_succ]
    ring

/-- The five-step head of the lower trace, from `B = 2*u` to `g*2^26 + 1`. -/
private theorem head (u q : ℕ) (hu : 27 * u + 7 = 16 * q) :
    shortcutStep^[5] (2 * u) = q + 1 := by
  obtain ⟨w, hw, hq⟩ : ∃ w, u = 16 * w + 11 ∧ q = 27 * w + 19 :=
    ⟨u / 16, by omega, by omega⟩
  subst hw
  subst hq
  rw [it5, evenStep (y := 16 * w + 11) (by ring),
    it4, oddStep (y := 8 * w + 5) (by ring),
    it3, oddStep (y := 12 * w + 8) (by ring),
    it2, evenStep (y := 18 * w + 13) (by ring),
    it1, oddStep (y := 9 * w + 6) (by ring)]
  ring

/-- The reused `u mod 2^32` lower trace: thirty-one shortcut steps from `B = 2*u`. -/
theorem lower_trace (u g : ℕ) (hg : 0 < g) (hu : 27 * u + 7 = 2 ^ 30 * g) :
    shortcutStep^[31] (2 * u) = 3 ^ 13 * g + 1 := by
  have split : shortcutStep^[31] (2 * u) = shortcutStep^[26] (shortcutStep^[5] (2 * u)) :=
    iterate_add_apply _ 26 5 _
  have h5 : shortcutStep^[5] (2 * u) = 2 ^ 26 * g + 1 := by
    refine head u (2 ^ 26 * g) ?_
    rw [hu]; ring
  have h26 : shortcutStep^[26] (2 ^ 26 * g + 1) = 3 ^ 13 * g + 1 := crest 13 g
  rw [split, h5, h26]

/-- The lower trace endpoint is strictly inside the original multiplier-38 interval of `B`. -/
theorem trace_price (u g : ℕ) (hg : 0 < g) (hu : 27 * u + 7 = 2 ^ 30 * g) :
    38 * (3 ^ 13 * g + 1) < 2 * u := by
  rw [show (2 : ℕ) ^ 30 = 1073741824 by norm_num] at hu
  rw [show (3 : ℕ) ^ 13 = 1594323 by norm_num]
  omega

/-- The upper word `O H H H O^n` from the label `9*B - 1` down onto `3^n*m - 1`. -/
theorem upper_word (n m u : ℕ) (hm : 0 < m) (hu : 27 * u + 7 = 8 * (2 ^ n * m)) :
    shortcutStep^[n + 4] (9 * (2 * u) - 1) = 3 ^ n * m - 1 := by
  have hp2 : 0 < 2 ^ n * m := Nat.mul_pos (pow_pos (by norm_num) _) hm
  have hp3 : 0 < 3 ^ n * m := Nat.mul_pos (pow_pos (by norm_num) _) hm
  have hu1 : 1 ≤ u := by omega
  have s1 : shortcutStep (9 * (2 * u) - 1) = 2 ^ 3 * (2 ^ n * m - 1) := by
    rw [oddStep (y := 9 * u - 1) (by omega)]
    rw [show (2 : ℕ) ^ 3 = 8 by norm_num]
    omega
  have s2 : shortcutStep^[3] (2 ^ 3 * (2 ^ n * m - 1)) = 2 ^ n * m - 1 := halvings 3 _
  have s3 : shortcutStep^[n] (2 ^ n * m - 1) = 3 ^ n * m - 1 :=
    oddRun n m _ _ (by omega) (by omega)
  have split : shortcutStep^[n + 4] (9 * (2 * u) - 1)
      = shortcutStep^[n] (shortcutStep^[4] (9 * (2 * u) - 1)) := iterate_add_apply _ n 4 _
  rw [split, it4, s1, s2, s3]

/-- The exit of `O^n H^h` is `9*c - 1` with a light helper `c` strictly inside `B`. -/
theorem exit_form (n h m u : ℕ) (hn : 29 ≤ n) (hm : 0 < m)
    (hu : 27 * u + 7 = 8 * (2 ^ n * m)) (hh : h % 54 = 24)
    (hgrow : 3 ^ n ≤ 2 ^ (n + h))
    (hcontact : 3 ^ n * m + 2 ^ h ≡ 1 [MOD 2 ^ (h + 7)]) :
    ∃ c : ℕ, 3 ^ n * m + 2 ^ h = 1 + 9 * 2 ^ h * c ∧ c % 9 = 1 ∧ 128 ∣ c ∧ 0 < c ∧
      c < 2 * u ∧ 38 * (c / 128) < 2 * u := by
  have hp2 : 0 < 2 ^ n * m := Nat.mul_pos (pow_pos (by norm_num) _) hm
  have hp3 : 0 < 3 ^ n * m := Nat.mul_pos (pow_pos (by norm_num) _) hm
  have hT : 0 < (2 : ℕ) ^ h := pow_pos (by norm_num) _
  -- the contact in additive form
  have hge : 1 ≤ 3 ^ n * m + 2 ^ h := by omega
  obtain ⟨k, hk0⟩ := (Nat.modEq_iff_dvd' hge).mp hcontact.symm
  have hk : 3 ^ n * m + 2 ^ h = 1 + 2 ^ (h + 7) * k := by
    generalize 2 ^ (h + 7) * k = Z at hk0
    omega
  -- the ternary residue of the height
  have h2h : 2 ^ h % 81 = 10 := by
    obtain ⟨w, rfl⟩ : ∃ w, h = 54 * w + 24 := ⟨h / 54, by omega⟩
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod,
      show (2 : ℕ) ^ 54 % 81 = 1 by norm_num, one_pow]
    norm_num
  have h2h7 : 2 ^ (h + 7) % 81 = 65 := by
    rw [pow_add, Nat.mul_mod, h2h]
    norm_num
  have h81 : (81 : ℕ) ∣ 3 ^ n := by
    obtain ⟨e, rfl⟩ : ∃ e, n = 4 + e := ⟨n - 4, by omega⟩
    exact ⟨3 ^ e, by rw [pow_add]; norm_num⟩
  obtain ⟨A, hA⟩ := h81
  have e1 : (3 ^ n * m + 2 ^ h) % 81 = 10 := by
    rw [hA, show 81 * A * m = 81 * (A * m) by ring, Nat.mul_add_mod]
    exact h2h
  have m1 : (2 : ℕ) ^ (h + 7) ≡ 65 [MOD 81] := h2h7
  have m2 : 1 + 2 ^ (h + 7) * k ≡ 1 + 65 * (k % 81) [MOD 81] :=
    (Nat.ModEq.add_left 1 (Nat.ModEq.mul_right k m1)).trans
      (Nat.ModEq.add_left 1 (Nat.ModEq.mul_left 65 (Nat.mod_modEq k 81).symm))
  have m3 : (1 + 2 ^ (h + 7) * k) % 81 = (1 + 65 * (k % 81)) % 81 := m2
  rw [← hk, e1] at m3
  have hk81 : k % 81 = 45 :=
    (show ∀ r : Fin 81, (1 + 65 * (r : ℕ)) % 81 = 10 → (r : ℕ) = 45 from by decide)
      ⟨k % 81, Nat.mod_lt _ (by norm_num)⟩ m3.symm
  obtain ⟨t, ht⟩ : ∃ t, k = 81 * t + 45 := ⟨k / 81, by omega⟩
  refine ⟨128 * (5 + 9 * t), ?_, by omega, ⟨5 + 9 * t, rfl⟩, by omega, ?_, ?_⟩
  · rw [hk, ht, pow_add]; ring
  all_goals {
    -- the two price clauses
    have hmain : 3 ^ n * m + 2 ^ h = 1 + 9 * 2 ^ h * (128 * (5 + 9 * t)) := by
      rw [hk, ht, pow_add]; ring
    have hX : 3 ^ n * m ≤ 2 ^ h * (2 ^ n * m) := by
      calc 3 ^ n * m ≤ 2 ^ (n + h) * m := Nat.mul_le_mul_right m hgrow
        _ = 2 ^ h * (2 ^ n * m) := by rw [pow_add]; ring
    have hmul : 2 ^ h * (9 * (128 * (5 + 9 * t))) + 1 = 3 ^ n * m + 2 ^ h := by
      rw [hmain]; ring
    have hbig : 3 ^ n * m + 2 ^ h ≤ 2 ^ h * (2 ^ n * m + 1) := by
      calc 3 ^ n * m + 2 ^ h ≤ 2 ^ h * (2 ^ n * m) + 2 ^ h := Nat.add_le_add_right hX _
        _ = 2 ^ h * (2 ^ n * m + 1) := by ring
    have hcancel : 2 ^ h * (9 * (128 * (5 + 9 * t))) < 2 ^ h * (2 ^ n * m + 1) := by
      linarith [hmul, hbig]
    have h9c : 9 * (128 * (5 + 9 * t)) < 2 ^ n * m + 1 := Nat.lt_of_mul_lt_mul_left hcancel
    generalize 2 ^ n * m = Xn at hu h9c
    omega
  }

/-- The exit written as the quotient of the prose: `Y = (3^n*m - 1)/2^h = 9*c - 1`, together with
the `H^h` orbit identity that reaches it. -/
theorem exit_quotient (n h m u : ℕ) (hn : 29 ≤ n) (hm : 0 < m)
    (hu : 27 * u + 7 = 8 * (2 ^ n * m)) (hh : h % 54 = 24)
    (hgrow : 3 ^ n ≤ 2 ^ (n + h))
    (hcontact : 3 ^ n * m + 2 ^ h ≡ 1 [MOD 2 ^ (h + 7)]) :
    ∃ c : ℕ, 2 ^ h ∣ 3 ^ n * m - 1 ∧ (3 ^ n * m - 1) / 2 ^ h = 9 * c - 1 ∧
      shortcutStep^[h] (3 ^ n * m - 1) = 9 * c - 1 ∧
      c % 9 = 1 ∧ 128 ∣ c ∧ 0 < c ∧ c < 2 * u ∧ 38 * (c / 128) < 2 * u := by
  obtain ⟨c, hmain, hc9, hc128, hcpos, hcB, hcprice⟩ :=
    exit_form n h m u hn hm hu hh hgrow hcontact
  have hp3 : 0 < 3 ^ n * m := Nat.mul_pos (pow_pos (by norm_num) _) hm
  have hT : 0 < (2 : ℕ) ^ h := pow_pos (by norm_num) _
  obtain ⟨d, hd⟩ : ∃ d, 9 * c = d + 1 := ⟨9 * c - 1, by omega⟩
  have hAd : 3 ^ n * m = 1 + 2 ^ h * d := by
    have step : 9 * 2 ^ h * c = 2 ^ h * d + 2 ^ h := by
      rw [show 9 * 2 ^ h * c = 2 ^ h * (9 * c) by ring, hd]; ring
    rw [step] at hmain
    omega
  have hsub : 3 ^ n * m - 1 = 2 ^ h * d := by omega
  refine ⟨c, ⟨d, hsub⟩, ?_, ?_, hc9, hc128, hcpos, hcB, hcprice⟩
  · rw [hsub, Nat.mul_div_cancel_left d hT]; omega
  · rw [hsub, halvings h d]; omega

/-- The whole purchase: the exit of the label, the lower trace, and the comparison at `B = 2*u`
with the rank retention, the original `Below` and the original-B interval all explicit. -/
theorem agreement {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (n h m u : ℕ) (hn : 29 ≤ n) (hm : 0 < m) (hmodd : m % 2 = 1)
    (hu : 27 * u + 7 = 8 * (2 ^ n * m)) (hh : h % 54 = 24)
    (hgrow : 3 ^ n ≤ 2 ^ (n + h))
    (hcontact : 3 ^ n * m + 2 ^ h ≡ 1 [MOD 2 ^ (h + 7)])
    (hVB : V (2 * u) = 2 * u)
    (hVlight : ∀ d : ℕ, 0 < d → 128 ∣ d → V d = d)
    (hbelow : TriplingAgreementBelowWith V P (2 * u))
    (hinterval : ∀ k : ℕ, 0 < k → 38 * k < V (2 * u) → (P k ↔ P 1)) :
    P (2 * u) ↔ P (9 * (2 * u) - 1) := by
  obtain ⟨c, hmain, hc9, hc128, hcpos, hcB, hcprice⟩ :=
    exit_form n h m u hn hm hu hh hgrow hcontact
  have hT : 0 < (2 : ℕ) ^ h := pow_pos (by norm_num) _
  have hp3 : 0 < 3 ^ n * m := Nat.mul_pos (pow_pos (by norm_num) _) hm
  -- the lower arm of the comparison
  obtain ⟨e, he⟩ : ∃ e, n = 27 + e := ⟨n - 27, by omega⟩
  have hgpos : 0 < 2 ^ e * m := Nat.mul_pos (pow_pos (by norm_num) _) hm
  have hu30 : 27 * u + 7 = 2 ^ 30 * (2 ^ e * m) := by
    rw [hu, he, pow_add]; ring
  have lowB : P (2 * u) ↔ P 1 :=
    (label hp (lower_trace u (2 ^ e * m) hgpos hu30)).trans
      (hinterval _ (by positivity) (by rw [hVB]; exact trace_price u (2 ^ e * m) hgpos hu30))
  -- the upper arm, through the exit of the variable height
  obtain ⟨d, hd⟩ : ∃ d, 9 * c = d + 1 := ⟨9 * c - 1, by omega⟩
  have hAd : 3 ^ n * m = 1 + 2 ^ h * d := by
    have step : 9 * 2 ^ h * c = 2 ^ h * d + 2 ^ h := by
      rw [show 9 * 2 ^ h * c = 2 ^ h * (9 * c) by ring, hd]; ring
    rw [step] at hmain
    omega
  have up2 : shortcutStep^[h] (3 ^ n * m - 1) = 9 * c - 1 := by
    rw [show 3 ^ n * m - 1 = 2 ^ h * d by omega, halvings h d]
    omega
  have upper : shortcutStep^[n + h + 4] (9 * (2 * u) - 1) = 9 * c - 1 := by
    rw [show n + h + 4 = h + (n + 4) by ring, iterate_add_apply,
      upper_word n m u hm hu, up2]
  -- the light helper is paid twice: by the original Below and by the original-B interval
  have hVc : V c = c := hVlight c hcpos hc128
  have hpair : P c ↔ P (9 * c - 1) := hbelow c hcpos hc9 (by rw [hVc, hVB]; exact hcB)
  obtain ⟨b, hb⟩ := hc128
  have hbpos : 0 < b := by omega
  have hcsmall : P c ↔ P 1 := by
    refine (label hp (show shortcutStep^[7] c = b from ?_)).trans
      (hinterval b hbpos (by rw [hVB]; rw [hb] at hcprice; simpa using hcprice))
    rw [hb, show (128 : ℕ) * b = 2 ^ 7 * b by norm_num]
    exact halvings 7 b
  exact ((lowB.trans hcsmall.symm).trans hpair).trans (label hp upper).symm

#print axioms halvings
#print axioms oddRun
#print axioms crest
#print axioms lower_trace
#print axioms trace_price
#print axioms upper_word
#print axioms exit_form
#print axioms exit_quotient
#print axioms agreement

end CollatzConjecture.TriplingClockThreeLowerSelectedVariableHeight

import Collatz.Ledger.MixedResiduesMore

/-! Explicit-regime double-merger obstruction (n-62ec76ae16, Theorem 1).

For `B k = 10 + 144k`, `X k = 89 + 1296k` and `t k = 17 + 243k = 2^L * u`
with `u` odd and prime to `3`, the shortcut iterates in the explicit
(tower/EO) regime have closed forms.  A merger of either arm inside the
regime forces the two parameters to be equal, so a nontrivial double-merger
helper must exit the explicit regime on at least one arm. -/
namespace CollatzConjecture.ExplicitRegimeMerger

def B (k : ℕ) : ℕ := 10 + 144 * k
def X (k : ℕ) : ℕ := 89 + 1296 * k
def t (k : ℕ) : ℕ := 17 + 243 * k
/-- EO-regime constant term: `1` at odd clocks, `2` at even clocks. -/
def y (a : ℕ) : ℕ := if Odd a then 1 else 2
/-- EO-regime odd count. -/
def o (a : ℕ) : ℕ := 3 + (a - 6) / 2

theorem step_two_mul (s : ℕ) : shortcutStep (2 * s) = s := by
  unfold shortcutStep
  rw [if_pos ⟨s, by ring⟩]
  omega

theorem step_two_mul_add_one (s : ℕ) : shortcutStep (2 * s + 1) = 3 * s + 2 := by
  unfold shortcutStep
  rw [if_neg (by intro h; obtain ⟨r, hr⟩ := h; omega)]
  omega

/-- Unique factorization for the explicit-regime deviation terms:
`3^p * 2^q * u = 3^p' * 2^q' * v` with `u, v` odd and prime to `3`
forces all three factors to agree. -/
theorem eq_of_pow_mul {p q p' q' u v : ℕ}
    (hu : Odd u) (hv : Odd v) (hu3 : ¬ 3 ∣ u) (hv3 : ¬ 3 ∣ v)
    (h : 3 ^ p * 2 ^ q * u = 3 ^ p' * 2 ^ q' * v) :
    p = p' ∧ q = q' ∧ u = v := by
  have hq : q = q' := by
    rcases le_total q q' with hle | hle
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      by_contra hd
      have hdpos : 0 < d := Nat.pos_of_ne_zero (fun hd0 => hd (by omega))
      have hcancel : 3 ^ p * u = 3 ^ p' * 2 ^ d * v := by
        apply Nat.mul_left_cancel (n := 2 ^ q) (by positivity)
        rw [pow_add] at h
        convert h using 1 <;> ring
      have hodd : Odd (3 ^ p * u) := (by decide : Odd (3 : ℕ)).pow.mul hu
      obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdpos)
      have heven : Even (3 ^ p' * 2 ^ (d' + 1) * v) :=
        ⟨3 ^ p' * 2 ^ d' * v, by ring⟩
      rw [hcancel] at hodd
      exact Nat.not_even_iff_odd.mpr hodd heven
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      by_contra hd
      have hdpos : 0 < d := Nat.pos_of_ne_zero (fun hd0 => hd (by omega))
      have hcancel : 3 ^ p * 2 ^ d * u = 3 ^ p' * v := by
        apply Nat.mul_left_cancel (n := 2 ^ q') (by positivity)
        rw [pow_add] at h
        convert h using 1 <;> ring
      have hodd : Odd (3 ^ p' * v) := (by decide : Odd (3 : ℕ)).pow.mul hv
      obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdpos)
      have heven : Even (3 ^ p * 2 ^ (d' + 1) * u) :=
        ⟨3 ^ p * 2 ^ d' * u, by ring⟩
      rw [← hcancel] at hodd
      exact Nat.not_even_iff_odd.mpr hodd heven
  subst hq
  have hp : p = p' := by
    rcases le_total p p' with hle | hle
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      by_contra hd
      have hdpos : 0 < d := Nat.pos_of_ne_zero (fun hd0 => hd (by omega))
      have hcancel : 2 ^ q * u = 3 ^ d * (2 ^ q * v) := by
        apply Nat.mul_left_cancel (n := 3 ^ p) (by positivity)
        rw [pow_add] at h
        convert h using 1 <;> ring
      obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdpos)
      have hdvd : 3 ∣ 2 ^ q * u := ⟨3 ^ d' * (2 ^ q * v), by rw [hcancel, pow_succ']; ring⟩
      rcases (by decide : Nat.Prime 3).dvd_mul.mp hdvd with h1 | h2
      · have : 3 ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow h1
        norm_num at this
      · exact hu3 h2
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      by_contra hd
      have hdpos : 0 < d := Nat.pos_of_ne_zero (fun hd0 => hd (by omega))
      have hcancel : 3 ^ d * (2 ^ q * u) = 2 ^ q * v := by
        apply Nat.mul_left_cancel (n := 3 ^ p') (by positivity)
        rw [pow_add] at h
        convert h using 1 <;> ring
      obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdpos)
      have hdvd : 3 ∣ 2 ^ q * v := ⟨3 ^ d' * (2 ^ q * u), by rw [← hcancel, pow_succ']; ring⟩
      rcases (by decide : Nat.Prime 3).dvd_mul.mp hdvd with h1 | h2
      · have : 3 ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow h1
        norm_num at this
      · exact hv3 h2
  subst hp
  refine ⟨rfl, rfl, ?_⟩
  apply Nat.mul_left_cancel (n := 3 ^ p * 2 ^ q) (by positivity)
  convert h using 1 <;> ring

theorem x_two (k : ℕ) : shortcutStep^[2] (X k) = 67 + 972 * k := by
  have h1 : shortcutStep (X k) = 134 + 1944 * k := by
    have : X k = 2 * (44 + 648 * k) + 1 := by unfold X; ring
    rw [this, step_two_mul_add_one]; ring
  have h2 : shortcutStep (134 + 1944 * k) = 67 + 972 * k := by
    have : 134 + 1944 * k = 2 * (67 + 972 * k) := by ring
    rw [this, step_two_mul]
  rw [Function.iterate_succ_apply', Function.iterate_one, h1, h2]

/-- Tower formula for the `X` arm, parametrized by `j = a' - 2`. -/
theorem x_formula_aux {k L u : ℕ} (ht : t k = 2 ^ L * u) :
    ∀ j : ℕ, j ≤ L + 2 →
      shortcutStep^[j + 2] (X k) + 1 = 3 ^ j * 2 ^ (L + 2 - j) * u := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [x_two]
    have : 67 + 972 * k + 1 = 4 * t k := by unfold t; ring
    rw [this, ht, show L + 2 - 0 = L + 2 by omega, pow_add]
    ring
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hstep : shortcutStep^[j + 1 + 2] (X k)
        = shortcutStep (shortcutStep^[j + 2] (X k)) := by
      rw [show j + 1 + 2 = (j + 2) + 1 by ring, Function.iterate_succ_apply']
    rw [hstep]
    set v := shortcutStep^[j + 2] (X k) with hv
    have hexp : L + 2 - j = (L + 1 - j) + 1 := by omega
    have hodd : Odd v := by
      rw [hexp, pow_succ] at ih'
      obtain ⟨w, hw⟩ : ∃ w, v + 1 = 2 * w :=
        ⟨3 ^ j * 2 ^ (L + 1 - j) * u, by rw [ih']; ring⟩
      exact ⟨w - 1, by omega⟩
    obtain ⟨s, hs⟩ := hodd
    rw [hs, step_two_mul_add_one]
    have hgoal : 3 * s + 2 + 1 = 3 ^ (j + 1) * 2 ^ (L + 2 - (j + 1)) * u := by
      have e1 : L + 2 - (j + 1) = L + 1 - j := by omega
      rw [e1, pow_succ]
      rw [hexp, pow_succ] at ih'
      ring_nf at ih' ⊢
      omega
    exact hgoal

/-- Tower formula for the `X` arm: for `2 ≤ a' ≤ L + 4`,
`T^[a'] (X k) = -1 + 3^(a'-2) * 2^(L+4-a') * u` over the integers. -/
theorem x_formula {k L u a' : ℕ} (ht : t k = 2 ^ L * u)
    (ha1 : 2 ≤ a') (ha2 : a' ≤ L + 4) :
    (shortcutStep^[a'] (X k) : ℤ)
      = -1 + 3 ^ (a' - 2) * 2 ^ (L + 4 - a') * u := by
  have h := x_formula_aux ht (a' - 2) (by omega)
  rw [show a' - 2 + 2 = a' by omega] at h
  have e : L + 2 - (a' - 2) = L + 4 - a' := by omega
  rw [e] at h
  have h' : (shortcutStep^[a'] (X k) : ℤ) + 1
      = 3 ^ (a' - 2) * 2 ^ (L + 4 - a') * u := by exact_mod_cast h
  push_cast at h'
  linarith

/-- An `X`-arm merger inside the explicit regime forces `k = v`. -/
theorem x_merger {k v L Lv u uv a' b' : ℕ}
    (ht : t k = 2 ^ L * u) (htv : t v = 2 ^ Lv * uv)
    (hu : Odd u) (huv : Odd uv) (hu3 : ¬ 3 ∣ u) (huv3 : ¬ 3 ∣ uv)
    (ha1 : 2 ≤ a') (ha2 : a' ≤ L + 4) (hb1 : 2 ≤ b') (hb2 : b' ≤ Lv + 4)
    (hmerge : shortcutStep^[a'] (X k) = shortcutStep^[b'] (X v)) :
    k = v := by
  have h1 := x_formula_aux ht (a' - 2) (by omega)
  have h2 := x_formula_aux htv (b' - 2) (by omega)
  rw [show a' - 2 + 2 = a' by omega, show L + 2 - (a' - 2) = L + 4 - a' by omega] at h1
  rw [show b' - 2 + 2 = b' by omega, show Lv + 2 - (b' - 2) = Lv + 4 - b' by omega] at h2
  rw [hmerge] at h1
  have hfact := eq_of_pow_mul hu huv hu3 huv3 (h1.symm.trans h2)
  obtain ⟨hp, hq, huu⟩ := hfact
  have hL : L = Lv := by omega
  have : t k = t v := by rw [ht, htv, hL, huu]
  unfold t at this
  omega

theorem b_seven {k L u : ℕ} (ht : t k = 2 ^ L * u) (hL : 3 ≤ L) :
    shortcutStep^[7] (B k) = 1 + 2 ^ (L - 3) * u := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le hL
  have h8 : t k = 8 * (2 ^ L' * u) := by
    rw [ht, pow_add]; ring
  have hk : k % 8 = 5 := by unfold t at h8; omega
  obtain ⟨m, hm⟩ : ∃ m, k = 8 * m + 5 := ⟨k / 8, by omega⟩
  subst hm
  have hsteps : shortcutStep^[7] (B (8 * m + 5)) = 155 + 243 * m := by
    have e1 : shortcutStep (B (8 * m + 5)) = 365 + 576 * m := by
      have h0 : B (8 * m + 5) = 2 * (365 + 576 * m) := by unfold B; ring
      rw [h0, step_two_mul]
    have e2 : shortcutStep (365 + 576 * m) = 548 + 864 * m := by
      have h0 : 365 + 576 * m = 2 * (182 + 288 * m) + 1 := by ring
      rw [h0, step_two_mul_add_one]; ring
    have e3 : shortcutStep (548 + 864 * m) = 274 + 432 * m := by
      have h0 : 548 + 864 * m = 2 * (274 + 432 * m) := by ring
      rw [h0, step_two_mul]
    have e4 : shortcutStep (274 + 432 * m) = 137 + 216 * m := by
      have h0 : 274 + 432 * m = 2 * (137 + 216 * m) := by ring
      rw [h0, step_two_mul]
    have e5 : shortcutStep (137 + 216 * m) = 206 + 324 * m := by
      have h0 : 137 + 216 * m = 2 * (68 + 108 * m) + 1 := by ring
      rw [h0, step_two_mul_add_one]; ring
    have e6 : shortcutStep (206 + 324 * m) = 103 + 162 * m := by
      have h0 : 206 + 324 * m = 2 * (103 + 162 * m) := by ring
      rw [h0, step_two_mul]
    have e7 : shortcutStep (103 + 162 * m) = 155 + 243 * m := by
      have h0 : 103 + 162 * m = 2 * (51 + 81 * m) + 1 := by ring
      rw [h0, step_two_mul_add_one]; ring
    rw [show (7 : ℕ) = 6 + 1 from rfl, Function.iterate_succ_apply,
      show (6 : ℕ) = 5 + 1 from rfl, Function.iterate_succ_apply,
      show (5 : ℕ) = 4 + 1 from rfl, Function.iterate_succ_apply,
      show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply,
      show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply,
      show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply,
      Function.iterate_one, e1, e2, e3, e4, e5, e6, e7]
  rw [hsteps]
  have ht' : 17 + 243 * (8 * m + 5) = 8 * (2 ^ L' * u) := by
    have := h8; unfold t at this; exact this
  have e : 3 + L' - 3 = L' := by omega
  rw [e]
  omega

/-- EO formula for the `B` arm at even offsets `j = 2r` from clock `7`,
proved together with the odd offset by induction on `r`. -/
theorem b_formula_pair {k L u : ℕ} (ht : t k = 2 ^ L * u) (hL : 3 ≤ L) :
    ∀ r : ℕ, 2 * r ≤ L - 3 →
      shortcutStep^[7 + 2 * r] (B k) = 1 + 3 ^ r * 2 ^ (L - 3 - 2 * r) * u ∧
      (2 * r + 1 ≤ L - 3 →
        shortcutStep^[7 + (2 * r + 1)] (B k)
          = 2 + 3 ^ (r + 1) * 2 ^ (L - 3 - (2 * r + 1)) * u) := by
  intro r
  induction r with
  | zero =>
    intro _
    constructor
    · simpa using b_seven ht hL
    · intro hj
      have h7 := b_seven ht hL
      have hstep : shortcutStep^[7 + (2 * 0 + 1)] (B k)
          = shortcutStep (shortcutStep^[7] (B k)) := by
        rw [show 7 + (2 * 0 + 1) = 7 + 1 by ring, Function.iterate_succ_apply']
      rw [hstep, h7]
      have hexp : L - 3 = (L - 4) + 1 := by omega
      have hodd : Odd (1 + 2 ^ (L - 3) * u) := by
        rw [hexp, pow_succ]
        obtain ⟨w, hw⟩ : ∃ w, 1 + 2 ^ (L - 4) * 2 * u = 2 * w + 1 :=
          ⟨2 ^ (L - 4) * u, by ring⟩
        rw [hw]; exact ⟨w, by ring⟩
      obtain ⟨s, hs⟩ := hodd
      rw [hs, step_two_mul_add_one]
      have e : L - 3 - (2 * 0 + 1) = L - 4 := by omega
      rw [e]
      rw [hexp, pow_succ] at hs
      ring_nf at hs ⊢
      omega
  | succ r ih =>
    intro hj
    have ih' := ih (by omega)
    have hodd_step := ih'.2 (by omega)
    constructor
    · -- even step from clock 7+(2r+1) to 7+2(r+1)
      have hstep : shortcutStep^[7 + 2 * (r + 1)] (B k)
          = shortcutStep (shortcutStep^[7 + (2 * r + 1)] (B k)) := by
        rw [show 7 + 2 * (r + 1) = (7 + (2 * r + 1)) + 1 by ring,
          Function.iterate_succ_apply']
      rw [hstep, hodd_step]
      have hexp : L - 3 - (2 * r + 1) = (L - 3 - 2 * (r + 1)) + 1 := by omega
      have heven : 2 + 3 ^ (r + 1) * 2 ^ (L - 3 - (2 * r + 1)) * u
          = 2 * (1 + 3 ^ (r + 1) * 2 ^ (L - 3 - 2 * (r + 1)) * u) := by
        rw [hexp, pow_succ]; ring
      rw [heven, step_two_mul]
    · intro hj1
      have heven_formula : shortcutStep^[7 + 2 * (r + 1)] (B k)
          = 1 + 3 ^ (r + 1) * 2 ^ (L - 3 - 2 * (r + 1)) * u := by
        have hstep : shortcutStep^[7 + 2 * (r + 1)] (B k)
            = shortcutStep (shortcutStep^[7 + (2 * r + 1)] (B k)) := by
          rw [show 7 + 2 * (r + 1) = (7 + (2 * r + 1)) + 1 by ring,
            Function.iterate_succ_apply']
        rw [hstep, hodd_step]
        have hexp : L - 3 - (2 * r + 1) = (L - 3 - 2 * (r + 1)) + 1 := by omega
        have heven : 2 + 3 ^ (r + 1) * 2 ^ (L - 3 - (2 * r + 1)) * u
            = 2 * (1 + 3 ^ (r + 1) * 2 ^ (L - 3 - 2 * (r + 1)) * u) := by
          rw [hexp, pow_succ]; ring
        rw [heven, step_two_mul]
      have hstep : shortcutStep^[7 + (2 * (r + 1) + 1)] (B k)
          = shortcutStep (shortcutStep^[7 + 2 * (r + 1)] (B k)) := by
        rw [show 7 + (2 * (r + 1) + 1) = (7 + 2 * (r + 1)) + 1 by ring,
          Function.iterate_succ_apply']
      rw [hstep, heven_formula]
      have hexp : L - 3 - 2 * (r + 1) = (L - 3 - (2 * (r + 1) + 1)) + 1 := by omega
      have hodd : Odd (1 + 3 ^ (r + 1) * 2 ^ (L - 3 - 2 * (r + 1)) * u) := by
        rw [hexp, pow_succ (2 : ℕ) (L - 3 - (2 * (r + 1) + 1))]
        obtain ⟨w, hw⟩ : ∃ w,
            1 + 3 ^ (r + 1) * (2 ^ (L - 3 - (2 * (r + 1) + 1)) * 2) * u
              = 2 * w + 1 :=
          ⟨3 ^ (r + 1) * 2 ^ (L - 3 - (2 * (r + 1) + 1)) * u, by ring⟩
        rw [hw]; exact ⟨w, by ring⟩
      obtain ⟨s, hs⟩ := hodd
      rw [hs, step_two_mul_add_one]
      rw [hexp, pow_succ (2 : ℕ) (L - 3 - (2 * (r + 1) + 1))] at hs
      ring_nf at hs ⊢
      omega

/-- EO formula for the `B` arm: for `7 ≤ a ≤ L + 3`,
`T^[a] (B k) = y a + 3^(o a - 3) * 2^(L + 4 - a) * u`. -/
theorem b_formula {k L u a : ℕ} (ht : t k = 2 ^ L * u) (hL : 3 ≤ L)
    (ha1 : 7 ≤ a) (ha2 : a ≤ L + 3) :
    shortcutStep^[a] (B k) = y a + 3 ^ (o a - 3) * 2 ^ (L + 4 - a) * u := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ha1
  -- now a = 7 + j
  rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
  · -- j = r + r
    have hj : 2 * r ≤ L - 3 := by omega
    subst hr
    have h := (b_formula_pair ht hL r hj).1
    rw [show 7 + (r + r) = 7 + 2 * r by ring]
    rw [h]
    have hy : y (7 + 2 * r) = 1 := by
      unfold y; rw [if_pos]; exact ⟨3 + r, by ring⟩
    have ho : o (7 + 2 * r) - 3 = r := by unfold o; omega
    have he : L + 4 - (7 + 2 * r) = L - 3 - 2 * r := by omega
    rw [hy, ho, he]
  · -- j = 2r + 1
    have hj : 2 * r + 1 ≤ L - 3 := by omega
    subst hr
    have h := (b_formula_pair ht hL r (by omega)).2 hj
    rw [show 7 + (2 * r + 1) = 7 + (2 * r + 1) from rfl]
    rw [h]
    have hy : y (7 + (2 * r + 1)) = 2 := by
      unfold y; rw [if_neg]
      intro hodd; obtain ⟨s, hs⟩ := hodd; omega
    have ho : o (7 + (2 * r + 1)) - 3 = r + 1 := by unfold o; omega
    have he : L + 4 - (7 + (2 * r + 1)) = L - 3 - (2 * r + 1) := by omega
    rw [hy, ho, he]

theorem y_cases (a : ℕ) : y a = 1 ∨ y a = 2 := by
  unfold y; split <;> simp

theorem eq_of_y_o {a b : ℕ} (ha : 7 ≤ a) (hb : 7 ≤ b)
    (hy : y a = y b) (ho : o a = o b) : a = b := by
  have hya : (Odd a ∧ y a = 1) ∨ (¬ Odd a ∧ y a = 2) := by
    unfold y; split_ifs with h
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨h, rfl⟩
  have hyb : (Odd b ∧ y b = 1) ∨ (¬ Odd b ∧ y b = 2) := by
    unfold y; split_ifs with h
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨h, rfl⟩
  unfold o at ho
  rcases hya with ⟨hoa, h1⟩ | ⟨hoa, h1⟩ <;> rcases hyb with ⟨hob, h2⟩ | ⟨hob, h2⟩
  · obtain ⟨r, hr⟩ := hoa; obtain ⟨s, hs⟩ := hob; omega
  · rw [h1, h2] at hy; norm_num at hy
  · rw [h1, h2] at hy; norm_num at hy
  · have hpa : ∃ r, a = 2 * r := by
      rcases Nat.even_or_odd a with ⟨r, hr⟩ | hodd
      · exact ⟨r, by omega⟩
      · exact absurd hodd hoa
    have hpb : ∃ s, b = 2 * s := by
      rcases Nat.even_or_odd b with ⟨s, hs⟩ | hodd
      · exact ⟨s, by omega⟩
      · exact absurd hodd hob
    obtain ⟨r, hr⟩ := hpa; obtain ⟨s, hs⟩ := hpb; omega

/-- A `B`-arm merger inside the EO regime forces `k = v`. -/
theorem b_merger {k v L Lv u uv a b : ℕ}
    (ht : t k = 2 ^ L * u) (htv : t v = 2 ^ Lv * uv)
    (hL : 3 ≤ L) (hLv : 3 ≤ Lv)
    (hu : Odd u) (huv : Odd uv) (hu3 : ¬ 3 ∣ u) (huv3 : ¬ 3 ∣ uv)
    (ha1 : 7 ≤ a) (ha2 : a ≤ L + 3) (hb1 : 7 ≤ b) (hb2 : b ≤ Lv + 3)
    (hmerge : shortcutStep^[a] (B k) = shortcutStep^[b] (B v)) :
    k = v := by
  rw [b_formula ht hL ha1 ha2, b_formula htv hLv hb1 hb2] at hmerge
  have hdev_a : (3 ^ (o a - 3) * 2 ^ (L + 4 - a) * u) % 2 = 0 := by
    have hexp : L + 4 - a = (L + 3 - a) + 1 := by omega
    have hev : Even (3 ^ (o a - 3) * 2 ^ (L + 4 - a) * u) :=
      ⟨3 ^ (o a - 3) * 2 ^ (L + 3 - a) * u, by rw [hexp, pow_succ]; ring⟩
    exact Nat.even_iff.mp hev
  have hdev_b : (3 ^ (o b - 3) * 2 ^ (Lv + 4 - b) * uv) % 2 = 0 := by
    have hexp : Lv + 4 - b = (Lv + 3 - b) + 1 := by omega
    have hev : Even (3 ^ (o b - 3) * 2 ^ (Lv + 4 - b) * uv) :=
      ⟨3 ^ (o b - 3) * 2 ^ (Lv + 3 - b) * uv, by rw [hexp, pow_succ]; ring⟩
    exact Nat.even_iff.mp hev
  have hy : y a = y b := by
    rcases y_cases a with h1 | h1 <;> rcases y_cases b with h2 | h2 <;>
      rw [h1, h2] at hmerge ⊢ <;> omega
  have hdev : 3 ^ (o a - 3) * 2 ^ (L + 4 - a) * u
      = 3 ^ (o b - 3) * 2 ^ (Lv + 4 - b) * uv := by
    rw [hy] at hmerge
    omega
  obtain ⟨hp, hq, huu⟩ := eq_of_pow_mul hu huv hu3 huv3 hdev
  have ho : o a = o b := by
    unfold o at hp ⊢; omega
  have hab : a = b := eq_of_y_o ha1 hb1 hy ho
  subst hab
  have hL' : L = Lv := by omega
  have : t k = t v := by rw [ht, htv, hL', huu]
  unfold t at this
  omega

/-- Double merger in the explicit regime on either arm forces `k = v`;
in particular a helper `B v < B k` cannot merge on both arms inside
the regime. -/
theorem double_merger {k v L Lv u uv a b a' b' : ℕ}
    (ht : t k = 2 ^ L * u) (htv : t v = 2 ^ Lv * uv)
    (hL : 3 ≤ L) (hLv : 3 ≤ Lv)
    (hu : Odd u) (huv : Odd uv) (hu3 : ¬ 3 ∣ u) (huv3 : ¬ 3 ∣ uv)
    (ha1 : 7 ≤ a) (ha2 : a ≤ L + 3) (hb1 : 7 ≤ b) (hb2 : b ≤ Lv + 3)
    (ha1' : 2 ≤ a') (ha2' : a' ≤ L + 4) (hb1' : 2 ≤ b') (hb2' : b' ≤ Lv + 4)
    (hmergeB : shortcutStep^[a] (B k) = shortcutStep^[b] (B v))
    (hmergeX : shortcutStep^[a'] (X k) = shortcutStep^[b'] (X v)) :
    k = v :=
  x_merger ht htv hu huv hu3 huv3 ha1' ha2' hb1' hb2' hmergeX

#print axioms x_formula
#print axioms x_merger
#print axioms b_seven
#print axioms b_formula
#print axioms b_merger
#print axioms double_merger

end CollatzConjecture.ExplicitRegimeMerger

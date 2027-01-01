import Mathlib

/-!
# Block-run descent for parity words of the shortcut Collatz map

`T n = n / 2` for even `n` and `T n = (3n + 1) / 2` for odd `n`. A parity word
`w : List Bool` (`true` = odd step) of length `K` with `J` odd letters acts on every
start that follows it by the exact affine law (`follows_eq`)

  `2^K · T^K(n) = 3^J · n + bohm w`.

A word is *supercritical* if `2^K < 3^J` and *subcritical* if `3^J < 2^K`.

* `super_iter`: along `W^a` with `W` supercritical, `D_W · n + c_W` is multiplied by
  `(3^J / 2^K)^a`, where `D_W = 3^J - 2^K`, `c_W = bohm W`. Hence
  `2^(K a) ≤ D_W · n + c_W` (`super_run_bound`); in particular no natural number follows
  `W^∞` (`no_supercritical_periodic`), e.g. `(1^L 0)^∞` for `L ≥ 2` (`no_constant_odd_run`).
* `sub_iter`: along `U^b` with `U` subcritical, `D_U · m - c_U` is multiplied by
  `(3^J' / 2^K')^b`, where `D_U = 2^K' - 3^J'`.
* `no_block_run_descent`: if an orbit follows `W^{a_0} U^{b_0} W^{a_1} U^{b_1} ⋯` and
  `D_W · n_r + c_W = d_r · 2^(K a_r + ε)`, then
  `D_U · d_{r+1} · 2^(K a_{r+1} + K' b_r + ε)
     = D_U · 3^(J a_r + J' b_r) · 2^ε · d_r + (2^(K' b_r) - 3^(J' b_r)) · K_0`
  with `K_0 = D_U c_W + D_W c_U`. Under the gap condition
  `D_U · 3^(J a_r + J' b_r) · 2^ε + (2^(K' b_r) - 3^(J' b_r)) · K_0 < D_U · 2^(K a_{r+1} + K' b_r + ε)`
  the positive integers `d_r` strictly decrease, which is impossible.
  `ε = 0` is always available (`dvd_super`); `ε = 1` holds when `D_W`, `c_W` are odd,
  `U` starts with an odd letter and every `b_r ≥ 1` (`dvd_super_eps_one`).
* For `W = 110`, `U = 10` (`D_W = D_U = 1`, `c_W = 5`, `c_U = 1`, `K_0 = 6`, `ε = 1`):
  `no_110_10_blocks` (`a_r = b_r = 1`), `no_110sq_10_blocks` (`a_r = 2`, `b_r = 1`) and
  `no_110_pow2_10_blocks` (`a_r = 2^r`, `b_r = 1`, odd density tending to `2/3 > 1/log₂ 3`).
* `no_subcritical_switching`: no natural number follows an infinite concatenation of words
  from a finite family of subcritical words, once a finite check below the descent threshold
  is done; `no_12_block_switching` is the case `{11010, 11011010}` with threshold `25`.

No statement here claims either open Collatz step.
-/

namespace CollatzConjecture.BlockRunDescent

/-- Shortcut Collatz map. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem two_mul_T_odd {n : ℕ} (h : n % 2 = 1) : 2 * T n = 3 * n + 1 := by
  unfold T; rw [ite_eq_right_iff.mpr (by omega)]; omega

theorem two_mul_T_even {n : ℕ} (h : n % 2 = 0) : 2 * T n = n := by
  unfold T; simp only [h, ↓reduceIte]; omega

/-- The numerator of a parity word: `2^K T^K n = 3^J n + bohm w`. -/
def bohm : List Bool → ℕ
  | [] => 0
  | false :: w => 2 * bohm w
  | true :: w => 3 ^ w.count true + 2 * bohm w

/-- `Follows w n`: the first `w.length` parities of the `T`-orbit of `n` are `w`. -/
def Follows : List Bool → ℕ → Prop
  | [], _ => True
  | b :: w, n => n % 2 = (if b then 1 else 0) ∧ Follows w (T n)

instance decFollows : ∀ (w : List Bool) (n : ℕ), Decidable (Follows w n)
  | [], _ => isTrue trivial
  | b :: w, n =>
    haveI := decFollows w (T n)
    inferInstanceAs (Decidable (n % 2 = (if b then 1 else 0) ∧ Follows w (T n)))

/-- **Exact affine law of a parity word.** -/
theorem follows_eq : ∀ (w : List Bool) (n : ℕ), Follows w n →
    2 ^ w.length * T^[w.length] n = 3 ^ w.count true * n + bohm w
  | [], n, _ => by simp [bohm]
  | true :: w, n, h => by
    obtain ⟨hp, hw⟩ := h
    have ih := follows_eq w (T n) hw
    have h2 := two_mul_T_odd (n := n) (by simpa using hp)
    simp only [List.length_cons, List.count_cons_self, bohm, Function.iterate_succ_apply]
    calc 2 ^ (w.length + 1) * T^[w.length] (T n)
        = 2 * (2 ^ w.length * T^[w.length] (T n)) := by ring
      _ = 2 * (3 ^ w.count true * T n + bohm w) := by rw [ih]
      _ = 3 ^ w.count true * (2 * T n) + 2 * bohm w := by ring
      _ = 3 ^ (w.count true + 1) * n + (3 ^ w.count true + 2 * bohm w) := by rw [h2]; ring
  | false :: w, n, h => by
    obtain ⟨hp, hw⟩ := h
    have ih := follows_eq w (T n) hw
    have h2 := two_mul_T_even (n := n) (by simpa using hp)
    simp only [List.length_cons, List.count_cons, bohm, Function.iterate_succ_apply]
    simp only [show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte, add_zero]
    calc 2 ^ (w.length + 1) * T^[w.length] (T n)
        = 2 * (2 ^ w.length * T^[w.length] (T n)) := by ring
      _ = 2 * (3 ^ w.count true * T n + bohm w) := by rw [ih]
      _ = 3 ^ w.count true * (2 * T n) + 2 * bohm w := by ring
      _ = 3 ^ w.count true * n + 2 * bohm w := by rw [h2]

theorem follows_append : ∀ (u v : List Bool) (n : ℕ),
    Follows (u ++ v) n ↔ Follows u n ∧ Follows v (T^[u.length] n)
  | [], v, n => by simp [Follows]
  | b :: u, v, n => by
    simp only [List.cons_append, Follows, follows_append u v (T n), List.length_cons,
      Function.iterate_succ_apply]
    tauto

theorem bohm_pos : ∀ w : List Bool, 0 < w.count true → 0 < bohm w
  | [], h => by simp at h
  | true :: w, _ => by simp only [bohm]; positivity
  | false :: w, h => by
    simp only [List.count_cons, show (false == true) = false from rfl, Bool.false_eq_true,
      ↓reduceIte, add_zero] at h
    simp only [bohm]; have := bohm_pos w h; omega

/-- The power `W^a` of a word. -/
def wpow (W : List Bool) : ℕ → List Bool
  | 0 => []
  | a + 1 => W ++ wpow W a

theorem length_wpow (W : List Bool) : ∀ a, (wpow W a).length = W.length * a
  | 0 => by simp [wpow]
  | a + 1 => by simp only [wpow, List.length_append, length_wpow W a]; ring

theorem count_wpow (W : List Bool) : ∀ a, (wpow W a).count true = W.count true * a
  | 0 => by simp [wpow]
  | a + 1 => by simp only [wpow, List.count_append, count_wpow W a]; ring

/-- Defect `3^J - 2^K` of a (supercritical) word. -/
def superDef (W : List Bool) : ℕ := 3 ^ W.count true - 2 ^ W.length

/-- Defect `2^K - 3^J` of a (subcritical) word. -/
def subDef (U : List Bool) : ℕ := 2 ^ U.length - 3 ^ U.count true

/-- The block constant `K_0 = D_U c_W + D_W c_U`. -/
def K0 (W U : List Bool) : ℕ := subDef U * bohm W + superDef W * bohm U

theorem super_step {W : List Bool} (hW : 2 ^ W.length < 3 ^ W.count true) {n : ℕ}
    (h : Follows W n) :
    2 ^ W.length * (superDef W * T^[W.length] n + bohm W) =
      3 ^ W.count true * (superDef W * n + bohm W) := by
  have e1 := follows_eq W n h
  have e2 : superDef W + 2 ^ W.length = 3 ^ W.count true := by
    unfold superDef; omega
  calc 2 ^ W.length * (superDef W * T^[W.length] n + bohm W)
      = superDef W * (2 ^ W.length * T^[W.length] n) + 2 ^ W.length * bohm W := by ring
    _ = superDef W * (3 ^ W.count true * n + bohm W) + 2 ^ W.length * bohm W := by rw [e1]
    _ = 3 ^ W.count true * (superDef W * n) + (superDef W + 2 ^ W.length) * bohm W := by ring
    _ = _ := by rw [e2]; ring

/-- **Supercritical runs.** Along `W^a`, `D_W n + c_W` is multiplied by `(3^J/2^K)^a`. -/
theorem super_iter {W : List Bool} (hW : 2 ^ W.length < 3 ^ W.count true) :
    ∀ (a n : ℕ), Follows (wpow W a) n →
      2 ^ (W.length * a) * (superDef W * T^[W.length * a] n + bohm W) =
        3 ^ (W.count true * a) * (superDef W * n + bohm W)
  | 0, n, _ => by simp
  | a + 1, n, h => by
    rw [wpow, follows_append] at h
    have ih := super_iter hW a _ h.2
    have hs := super_step hW h.1
    rw [show W.length * (a + 1) = W.length * a + W.length by ring, Function.iterate_add_apply,
      show W.count true * (a + 1) = W.count true * a + W.count true by ring, pow_add, pow_add]
    calc 2 ^ (W.length * a) * 2 ^ W.length *
          (superDef W * T^[W.length * a] (T^[W.length] n) + bohm W)
        = 2 ^ W.length * (2 ^ (W.length * a) *
          (superDef W * T^[W.length * a] (T^[W.length] n) + bohm W)) := by ring
      _ = 2 ^ W.length * (3 ^ (W.count true * a) *
          (superDef W * T^[W.length] n + bohm W)) := by rw [ih]
      _ = 3 ^ (W.count true * a) *
          (2 ^ W.length * (superDef W * T^[W.length] n + bohm W)) := by ring
      _ = _ := by rw [hs]; ring

/-- Along `W^a`, `2^(K a)` divides `D_W n + c_W`. -/
theorem dvd_super {W : List Bool} (hW : 2 ^ W.length < 3 ^ W.count true) {a n : ℕ}
    (h : Follows (wpow W a) n) : 2 ^ (W.length * a) ∣ superDef W * n + bohm W := by
  have e := super_iter hW a n h
  have hcop : Nat.Coprime (2 ^ (W.length * a)) (3 ^ (W.count true * a)) :=
    Nat.Coprime.pow _ _ (by norm_num)
  exact hcop.dvd_of_dvd_mul_left ⟨_, e.symm⟩

/-- **Quantitative supercritical bound:** a start following `W^a` has
`2^(K a) ≤ D_W n + c_W`. -/
theorem super_run_bound {W : List Bool} (hW : 2 ^ W.length < 3 ^ W.count true) {a n : ℕ}
    (h : Follows (wpow W a) n) : 2 ^ (W.length * a) ≤ superDef W * n + bohm W := by
  have hJ : 0 < W.count true := by
    rcases Nat.eq_zero_or_pos (W.count true) with h0 | h0
    · rw [h0] at hW; simp at hW
    · exact h0
  exact Nat.le_of_dvd (by have := bohm_pos W hJ; omega) (dvd_super hW h)

/-- No natural number follows a supercritical word forever. -/
theorem no_supercritical_periodic {W : List Bool} (hW : 2 ^ W.length < 3 ^ W.count true)
    (n : ℕ) : ¬ ∀ a, Follows (wpow W a) n := by
  intro h
  have hK : 0 < W.length := by
    rcases Nat.eq_zero_or_pos W.length with h0 | h0
    · simp [List.length_eq_zero_iff.mp h0] at hW
    · exact h0
  have hb := super_run_bound hW (h (superDef W * n + bohm W))
  have : superDef W * n + bohm W < 2 ^ (W.length * (superDef W * n + bohm W)) :=
    calc superDef W * n + bohm W < 2 ^ (superDef W * n + bohm W) := Nat.lt_two_pow_self
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ hK)
  omega

theorem two_pow_succ_lt_three_pow : ∀ L : ℕ, 2 ≤ L → 2 ^ (L + 1) < 3 ^ L
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by norm_num
  | L + 3, _ => by
    have ih : 2 ^ (L + 3) < 3 ^ (L + 2) := two_pow_succ_lt_three_pow (L + 2) (by omega)
    have e1 : 2 ^ (L + 3 + 1) = 2 * 2 ^ (L + 3) := by ring
    have e2 : 3 ^ (L + 3) = 3 * 3 ^ (L + 2) := by ring
    rw [e1, e2]; omega

/-- **Constant odd runs.** For `L ≥ 2` no natural number follows `(1^L 0)^∞`. -/
theorem no_constant_odd_run (L : ℕ) (hL : 2 ≤ L) (n : ℕ) :
    ¬ ∀ a, Follows (wpow (List.replicate L true ++ [false]) a) n := by
  apply no_supercritical_periodic
  simpa [List.count_replicate] using two_pow_succ_lt_three_pow L hL

theorem sub_step {U : List Bool} (hU : 3 ^ U.count true < 2 ^ U.length) {m : ℕ}
    (h : Follows U m) :
    (2 : ℤ) ^ U.length * ((subDef U : ℤ) * (T^[U.length] m : ℕ) - bohm U) =
      3 ^ U.count true * ((subDef U : ℤ) * m - bohm U) := by
  have e1 : (2 : ℤ) ^ U.length * (T^[U.length] m : ℕ) = 3 ^ U.count true * m + bohm U := by
    exact_mod_cast follows_eq U m h
  have e2 : (subDef U : ℤ) = 2 ^ U.length - 3 ^ U.count true := by
    unfold subDef; push_cast [hU.le]; ring
  rw [e2]
  linear_combination ((2 : ℤ) ^ U.length - 3 ^ U.count true) * e1

/-- **Subcritical runs.** Along `U^b`, `D_U m - c_U` is multiplied by `(3^J'/2^K')^b`. -/
theorem sub_iter {U : List Bool} (hU : 3 ^ U.count true < 2 ^ U.length) :
    ∀ (b m : ℕ), Follows (wpow U b) m →
      (2 : ℤ) ^ (U.length * b) * ((subDef U : ℤ) * (T^[U.length * b] m : ℕ) - bohm U) =
        3 ^ (U.count true * b) * ((subDef U : ℤ) * m - bohm U)
  | 0, m, _ => by simp
  | b + 1, m, h => by
    rw [wpow, follows_append] at h
    have ih := sub_iter hU b _ h.2
    have hs := sub_step hU h.1
    rw [show U.length * (b + 1) = U.length * b + U.length by ring, Function.iterate_add_apply,
      show U.count true * (b + 1) = U.count true * b + U.count true by ring, pow_add, pow_add]
    calc (2 : ℤ) ^ (U.length * b) * 2 ^ U.length *
          ((subDef U : ℤ) * (T^[U.length * b] (T^[U.length] m) : ℕ) - bohm U)
        = 2 ^ U.length * (2 ^ (U.length * b) *
          ((subDef U : ℤ) * (T^[U.length * b] (T^[U.length] m) : ℕ) - bohm U)) := by ring
      _ = 2 ^ U.length * (3 ^ (U.count true * b) *
          ((subDef U : ℤ) * (T^[U.length] m : ℕ) - bohm U)) := by rw [ih]
      _ = 3 ^ (U.count true * b) *
          (2 ^ U.length * ((subDef U : ℤ) * (T^[U.length] m : ℕ) - bohm U)) := by ring
      _ = _ := by rw [hs]; ring

/-- The descent step of an abstract linear recurrence `Z e' = X e + Y`. -/
theorem descent_step {X Y Z e e' : ℤ} (h : Z * e' = X * e + Y) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (he : 1 ≤ e) (hg : X + Y < Z) : e' < e := by
  by_contra hc
  replace hc := not_lt.mp hc
  have hZ : 0 < Z := by linarith
  have h1 : Z * e ≤ Z * e' := mul_le_mul_of_nonneg_left hc hZ.le
  have h2 : Y ≤ Y * e := le_mul_of_one_le_right hY he
  have h3 : (X + Y) * e < Z * e := mul_lt_mul_of_pos_right hg (by linarith)
  nlinarith

/-- **General block-run descent.** -/
theorem no_block_run_descent (W U : List Bool)
    (hW : 2 ^ W.length < 3 ^ W.count true) (hU : 3 ^ U.count true < 2 ^ U.length)
    (a b n : ℕ → ℕ) (ε : ℕ)
    (hfw : ∀ r, Follows (wpow W (a r)) (n r))
    (hfu : ∀ r, Follows (wpow U (b r)) (T^[W.length * a r] (n r)))
    (hnext : ∀ r, n (r + 1) = T^[U.length * b r] (T^[W.length * a r] (n r)))
    (hε : ∀ r, 2 ^ (W.length * a r + ε) ∣ superDef W * n r + bohm W)
    (hgap : ∀ r, subDef U * (3 ^ (W.count true * a r + U.count true * b r) * 2 ^ ε) +
        (2 ^ (U.length * b r) - 3 ^ (U.count true * b r)) * K0 W U <
        subDef U * 2 ^ (W.length * a (r + 1) + U.length * b r + ε)) : False := by
  have hJ : 0 < W.count true := by
    rcases Nat.eq_zero_or_pos (W.count true) with h0 | h0
    · rw [h0] at hW; simp at hW
    · exact h0
  have hc := bohm_pos W hJ
  set e : ℕ → ℕ := fun r => (superDef W * n r + bohm W) / 2 ^ (W.length * a r + ε) with he_def
  have he : ∀ r, superDef W * n r + bohm W = 2 ^ (W.length * a r + ε) * e r := fun r =>
    (Nat.mul_div_cancel' (hε r)).symm
  have hepos : ∀ r, 1 ≤ e r := by
    intro r
    rcases Nat.eq_zero_or_pos (e r) with h0 | h0
    · have := he r; rw [h0, mul_zero] at this; omega
    · exact h0
  have hdesc : ∀ r, e (r + 1) < e r := by
    intro r
    set m := T^[W.length * a r] (n r) with hm
    have h1 : superDef W * m + bohm W = 3 ^ (W.count true * a r) * 2 ^ ε * e r := by
      have hs := super_iter hW (a r) (n r) (hfw r)
      rw [he r, pow_add] at hs
      have hpos : 0 < 2 ^ (W.length * a r) := by positivity
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [hs]; ring
    have h2 := sub_iter hU (b r) m (hfu r)
    rw [← hnext r] at h2
    have h3 := he (r + 1)
    have hQ : 3 ^ (U.count true * b r) ≤ 2 ^ (U.length * b r) := by
      rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left hU.le _
    have h1' : (superDef W : ℤ) * m + bohm W = 3 ^ (W.count true * a r) * 2 ^ ε * e r := by
      exact_mod_cast h1
    have h3' : (superDef W : ℤ) * n (r + 1) + bohm W =
        2 ^ (W.length * a (r + 1) + ε) * e (r + 1) := by exact_mod_cast h3
    have hrec : ((subDef U : ℤ) * 2 ^ (W.length * a (r + 1) + U.length * b r + ε)) *
        (e (r + 1) : ℤ) =
        ((subDef U : ℤ) * (3 ^ (W.count true * a r + U.count true * b r) * 2 ^ ε)) *
          (e r : ℤ) +
        ((2 : ℤ) ^ (U.length * b r) - 3 ^ (U.count true * b r)) * (K0 W U : ℤ) := by
      unfold K0; push_cast
      linear_combination (superDef W : ℤ) * h2 -
        (subDef U : ℤ) * 2 ^ (U.length * b r) * h3' +
        (subDef U : ℤ) * 3 ^ (U.count true * b r) * h1'
    have hg : ((subDef U : ℤ) * (3 ^ (W.count true * a r + U.count true * b r) * 2 ^ ε)) +
        ((2 : ℤ) ^ (U.length * b r) - 3 ^ (U.count true * b r)) * (K0 W U : ℤ) <
        (subDef U : ℤ) * 2 ^ (W.length * a (r + 1) + U.length * b r + ε) := by
      have := hgap r
      have hc : ((2 ^ (U.length * b r) - 3 ^ (U.count true * b r) : ℕ) : ℤ) =
          (2 : ℤ) ^ (U.length * b r) - 3 ^ (U.count true * b r) := by
        push_cast [hQ]; ring
      rw [← hc]; exact_mod_cast this
    have hQ' : (0 : ℤ) ≤ ((2 : ℤ) ^ (U.length * b r) - 3 ^ (U.count true * b r)) * K0 W U := by
      apply mul_nonneg _ (by positivity)
      have : ((3 ^ (U.count true * b r) : ℕ) : ℤ) ≤ ((2 ^ (U.length * b r) : ℕ) : ℤ) := by
        exact_mod_cast hQ
      push_cast at this; linarith
    have := descent_step hrec (by positivity) hQ' (by exact_mod_cast hepos r) hg
    exact_mod_cast this
  have hbound : ∀ r, e r + r ≤ e 0 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih => have := hdesc r; omega
  have := hbound (e 0 + 1)
  omega

/-- `ε = 1`: if `D_W` and `c_W` are odd and `U` starts with an odd letter, then the
quotient `d_r` is even. -/
theorem dvd_super_eps_one {W U : List Bool} (hW : 2 ^ W.length < 3 ^ W.count true)
    (hDodd : superDef W % 2 = 1) (hcodd : bohm W % 2 = 1) (hU0 : U.head? = some true)
    {a b n : ℕ} (hb : 1 ≤ b) (hfw : Follows (wpow W a) n)
    (hfu : Follows (wpow U b) (T^[W.length * a] n)) :
    2 ^ (W.length * a + 1) ∣ superDef W * n + bohm W := by
  obtain ⟨d, hd⟩ := dvd_super hW hfw
  have hs := super_iter hW a n hfw
  rw [hd] at hs
  have hm : superDef W * T^[W.length * a] n + bohm W = 3 ^ (W.count true * a) * d := by
    have hpos : 0 < 2 ^ (W.length * a) := by positivity
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [hs]; ring
  have hodd : T^[W.length * a] n % 2 = 1 := by
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    cases U with
    | nil => simp at hU0
    | cons x U' =>
      simp only [List.head?_cons, Option.some.injEq] at hU0
      subst hU0
      rw [wpow, List.cons_append] at hfu
      obtain ⟨hp, -⟩ := hfu
      simpa using hp
  have h3 : 3 ^ (W.count true * a) % 2 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have hdeven : d % 2 = 0 := by
    have e1 : (superDef W * T^[W.length * a] n + bohm W) % 2 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, hDodd, hodd, hcodd]
    rw [hm, Nat.mul_mod, h3] at e1
    simpa using e1
  obtain ⟨k, rfl⟩ : 2 ∣ d := Nat.dvd_of_mod_eq_zero hdeven
  exact ⟨k, by rw [hd, pow_succ]; ring⟩

/-- Start of block `r` in the pattern `W^{a_0} U^{b_0} W^{a_1} U^{b_1} ⋯`. -/
def blockStart (KW KU : ℕ) (a b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => blockStart KW KU a b r + KW * a r + KU * b r

theorem iterate_blockStart_succ (KW KU : ℕ) (a b : ℕ → ℕ) (N r : ℕ) :
    T^[blockStart KW KU a b (r + 1)] N =
      T^[KU * b r] (T^[KW * a r] (T^[blockStart KW KU a b r] N)) := by
  rw [blockStart, show blockStart KW KU a b r + KW * a r + KU * b r =
    KU * b r + (KW * a r + blockStart KW KU a b r) by ring,
    Function.iterate_add_apply, Function.iterate_add_apply]

/-- **Block-run descent, orbit form, `ε = 0`.** -/
theorem no_orbit_block_run (W U : List Bool)
    (hW : 2 ^ W.length < 3 ^ W.count true) (hU : 3 ^ U.count true < 2 ^ U.length)
    (a b : ℕ → ℕ)
    (hgap : ∀ r, subDef U * 3 ^ (W.count true * a r + U.count true * b r) +
        (2 ^ (U.length * b r) - 3 ^ (U.count true * b r)) * K0 W U <
        subDef U * 2 ^ (W.length * a (r + 1) + U.length * b r)) (N : ℕ) :
    ¬ ∀ r, Follows (wpow W (a r) ++ wpow U (b r))
      (T^[blockStart W.length U.length a b r] N) := by
  intro h
  have hf := fun r => (follows_append _ _ _).mp (h r)
  apply no_block_run_descent W U hW hU a b (fun r => T^[blockStart W.length U.length a b r] N) 0
  · exact fun r => (hf r).1
  · intro r; have := (hf r).2; rwa [length_wpow] at this
  · intro r; exact iterate_blockStart_succ _ _ _ _ _ _
  · intro r; simpa using dvd_super hW (hf r).1
  · intro r; simpa using hgap r

/-- **Block-run descent, orbit form, `ε = 1`.** -/
theorem no_orbit_block_run_eps_one (W U : List Bool)
    (hW : 2 ^ W.length < 3 ^ W.count true) (hU : 3 ^ U.count true < 2 ^ U.length)
    (hDodd : superDef W % 2 = 1) (hcodd : bohm W % 2 = 1) (hU0 : U.head? = some true)
    (a b : ℕ → ℕ) (hb : ∀ r, 1 ≤ b r)
    (hgap : ∀ r, subDef U * (3 ^ (W.count true * a r + U.count true * b r) * 2) +
        (2 ^ (U.length * b r) - 3 ^ (U.count true * b r)) * K0 W U <
        subDef U * 2 ^ (W.length * a (r + 1) + U.length * b r + 1)) (N : ℕ) :
    ¬ ∀ r, Follows (wpow W (a r) ++ wpow U (b r))
      (T^[blockStart W.length U.length a b r] N) := by
  intro h
  have hf := fun r => (follows_append _ _ _).mp (h r)
  have hfu : ∀ r, Follows (wpow U (b r))
      (T^[W.length * a r] (T^[blockStart W.length U.length a b r] N)) := by
    intro r; have := (hf r).2; rwa [length_wpow] at this
  apply no_block_run_descent W U hW hU a b (fun r => T^[blockStart W.length U.length a b r] N) 1
  · exact fun r => (hf r).1
  · exact hfu
  · intro r; exact iterate_blockStart_succ _ _ _ _ _ _
  · intro r; exact dvd_super_eps_one hW hDodd hcodd hU0 (hb r) (hf r).1 (hfu r)
  · intro r; simpa using hgap r

/-- The supercritical word `110` and the subcritical word `10`. -/
abbrev w110 : List Bool := [true, true, false]
abbrev w10 : List Bool := [true, false]

theorem w110_data : w110.length = 3 ∧ w110.count true = 2 ∧ superDef w110 = 1 ∧
    bohm w110 = 5 ∧ w10.length = 2 ∧ w10.count true = 1 ∧ subDef w10 = 1 ∧ bohm w10 = 1 ∧
    K0 w110 w10 = 6 := by decide

/-- **`(110 10)^∞`:** no natural number follows it (gap `2·27 + 6 = 60 < 64`). -/
theorem no_110_10_blocks (N : ℕ) :
    ¬ ∀ r, Follows (wpow w110 1 ++ wpow w10 1)
      (T^[blockStart 3 2 (fun _ => 1) (fun _ => 1) r] N) :=
  no_orbit_block_run_eps_one w110 w10 (by decide) (by decide) (by decide) (by decide) rfl
    (fun _ => 1) (fun _ => 1) (fun _ => le_rfl) (fun _ => by decide) N

/-- **`(110 110 10)^∞`:** no natural number follows it (gap `2·243 + 6 = 492 < 512`). -/
theorem no_110sq_10_blocks (N : ℕ) :
    ¬ ∀ r, Follows (wpow w110 2 ++ wpow w10 1)
      (T^[blockStart 3 2 (fun _ => 2) (fun _ => 1) r] N) :=
  no_orbit_block_run_eps_one w110 w10 (by decide) (by decide) (by decide) (by decide) rfl
    (fun _ => 2) (fun _ => 1) (fun _ => le_rfl) (fun _ => by decide) N

theorem gap_pow2 (r : ℕ) :
    1 * (3 ^ (2 * 2 ^ r + 1 * 1) * 2) + (2 ^ (2 * 1) - 3 ^ (1 * 1)) * 6 <
      1 * 2 ^ (3 * 2 ^ (r + 1) + 2 * 1 + 1) := by
  have hx : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  set x := 2 ^ r with hxdef
  have e1 : 3 ^ (2 * x + 1 * 1) * 2 = 6 * 9 ^ x := by
    rw [show 2 * x + 1 * 1 = 2 * x + 1 by ring, pow_succ, pow_mul]; norm_num; ring
  have e2 : 2 ^ (3 * 2 ^ (r + 1) + 2 * 1 + 1) = 8 * 64 ^ x := by
    rw [pow_succ 2 r, ← hxdef, show 3 * (x * 2) + 2 * 1 + 1 = 6 * x + 3 by ring, pow_add,
      pow_mul]
    norm_num; ring
  have h9 : 9 ^ x ≤ 64 ^ x := Nat.pow_le_pow_left (by norm_num) x
  have h64 : 64 ≤ 64 ^ x := by
    calc 64 = 64 ^ 1 := by norm_num
      _ ≤ 64 ^ x := Nat.pow_le_pow_right (by norm_num) hx
  rw [one_mul, one_mul, e1, e2]
  norm_num
  omega

/-- **`110^{2^r} 10` blocks:** no natural number follows
`110^{1} 10 110^{2} 10 110^{4} 10 ⋯`, a pattern whose odd density tends to `2/3`. -/
theorem no_110_pow2_10_blocks (N : ℕ) :
    ¬ ∀ r, Follows (wpow w110 (2 ^ r) ++ wpow w10 1)
      (T^[blockStart 3 2 (fun r => 2 ^ r) (fun _ => 1) r] N) := by
  have hd := w110_data
  refine no_orbit_block_run_eps_one w110 w10 (by decide) (by decide) (by decide) (by decide) rfl
    (fun r => 2 ^ r) (fun _ => 1) (fun _ => le_rfl) (fun r => ?_) N
  rw [hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2]
  simpa only [hd.1, hd.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1] using gap_pow2 r

/-- **Subcritical switching.** For a finite family `ws` of subcritical words with common
descent threshold `N0` (`bohm w < (2^K - 3^J) · N0`), if no start below `N0` follows two
consecutive words of the family, then no natural number follows an infinite
concatenation of words of `ws`. -/
theorem no_subcritical_switching (ws : List (List Bool)) (N0 : ℕ)
    (hdesc : ∀ w ∈ ws, 3 ^ w.count true < 2 ^ w.length ∧ bohm w < subDef w * N0)
    (hsmall : ∀ n < N0, ∀ w ∈ ws, ∀ w' ∈ ws, Follows w n → ¬ Follows w' (T^[w.length] n))
    (s : ℕ → List Bool) (hs : ∀ r, s r ∈ ws) (n : ℕ → ℕ)
    (hf : ∀ r, Follows (s r) (n r)) (hnext : ∀ r, n (r + 1) = T^[(s r).length] (n r)) :
    False := by
  have hbig : ∀ r, N0 ≤ n r := by
    intro r
    by_contra hlt
    replace hlt := not_le.mp hlt
    exact hsmall (n r) hlt (s r) (hs r) (s (r + 1)) (hs (r + 1)) (hf r)
      (by rw [← hnext r]; exact hf (r + 1))
  have hdec : ∀ r, n (r + 1) < n r := by
    intro r
    obtain ⟨hU, hc⟩ := hdesc (s r) (hs r)
    have e := follows_eq (s r) (n r) (hf r)
    rw [← hnext r] at e
    have hD : subDef (s r) + 3 ^ (s r).count true = 2 ^ (s r).length := by
      unfold subDef; omega
    have h1 : subDef (s r) * N0 ≤ subDef (s r) * n r := Nat.mul_le_mul_left _ (hbig r)
    have h2 : 2 ^ (s r).length * n (r + 1) < 2 ^ (s r).length * n r := by
      rw [e, ← hD]; nlinarith
    exact Nat.lt_of_mul_lt_mul_left h2
  have hbound : ∀ r, n r + r ≤ n 0 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih => have := hdec r; omega
  have := hbound (n 0 + 1)
  omega

/-- The two subcritical blocks `11010` (`T^5 n = (27 n + 23)/32`) and `11011010`
(`T^8 n = (243 n + 319)/256`). -/
abbrev blkA : List Bool := [true, true, false, true, false]
abbrev blkB : List Bool := [true, true, false, true, true, false, true, false]

theorem blk_data : bohm blkA = 23 ∧ subDef blkA = 5 ∧ bohm blkB = 319 ∧ subDef blkB = 13 := by
  decide

/-- **`{11010, 11011010}` switching:** no natural number follows any infinite
concatenation of the blocks `11010` and `11011010`. -/
theorem no_12_block_switching (s : ℕ → List Bool) (hs : ∀ r, s r ∈ [blkA, blkB])
    (n : ℕ → ℕ) (hf : ∀ r, Follows (s r) (n r))
    (hnext : ∀ r, n (r + 1) = T^[(s r).length] (n r)) : False :=
  no_subcritical_switching [blkA, blkB] 25 (by decide) (by decide +kernel) s hs n hf hnext

end CollatzConjecture.BlockRunDescent

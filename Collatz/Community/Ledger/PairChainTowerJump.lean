import Collatz.Ledger.MixedResiduesMore

/-!
# The pair chain and the (2;1,4) tower jump at every height

`T = CollatzConjecture.shortcutStep`. A *pair state* `(d, c, y, z)` carries the invariant
`z = 3^d y + c` (in `ℤ`). One step applies `T` to both members, and `(d, c)` moves by the
six-case rule of n-402bbeffec Lemma 2 (Petojević–Tamura Lemma 11.1), driven by the parity of
`c` and of `y`:

* `c` even, `y` even: `(d, c/2)`
* `c` even, `y` odd: `(d, (3c+1-3^d)/2)`
* `c` odd, `y` even: `(d+1, (3c+1)/2)`
* `c` odd, `y` odd, `d ≥ 1`: `(d-1, (c-3^(d-1))/2)`
* `c` odd, `y` odd, `d = 0`: the roles swap, giving `(1, (1-3c)/2)`

Results:

* `inv_iter` : the invariant holds along the whole run, and the pair is
  `{T^t y₀, T^t z₀}` in some order.
* `merge_of_absorbed` : if the run reaches `(0,0)` at time `t`, then `T^t y₀ = T^t z₀`.
* `rule_congr` : the `(d,c)` run is determined by `(d₀,c₀)` and the residues of `y₀, z₀`
  mod `2^t`, so an absorbed residue class is absorbed for every member.
* `tower_jump` (the target): for `B = 10+144k`, `243k+17 = 2^h w`, `E = h+2`, if the run from
  `(1, 2, x₁, x)`, with `x₁ = 3^(h+1) w - 1` and `x = 3^E w - 1 = 3 x₁ + 2`, reaches `(0,0)`
  within `b` steps, then `T^(4+E+b)(4B-1) = T^(E-1+b)(2^(E-1) w - 1)` and
  `0 < 2^(E-1) w - 1 < 4B-1`. This holds for every `h` and every `w`.
-/

namespace PairChainTowerJump

open CollatzConjecture

local notation "T" => shortcutStep

theorem T_even {n : ℕ} (h : n % 2 = 0) : T n = n / 2 := by
  unfold shortcutStep; rw [if_pos (Nat.even_iff.2 h)]

theorem T_odd {n : ℕ} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  unfold shortcutStep; rw [if_neg (by rw [Nat.not_even_iff_odd, Nat.odd_iff]; exact h)]

/-- A pair state. -/
structure St where
  d : ℕ
  c : ℤ
  y : ℕ
  z : ℕ

/-- The six-case rule on `(d, c)`, driven by the parity bit `py` of `y`; it also reports a swap. -/
def rule (d : ℕ) (c : ℤ) (py : ℕ) : ℕ × ℤ × Bool :=
  if c % 2 = 0 then
    if py = 0 then (d, c / 2, false) else (d, (3 * c + 1 - 3 ^ d) / 2, false)
  else if py = 0 then (d + 1, (3 * c + 1) / 2, false)
  else if d = 0 then (1, (1 - 3 * c) / 2, true)
  else (d - 1, (c - 3 ^ (d - 1)) / 2, false)

/-- One step of the pair chain. -/
def step (s : St) : St :=
  let r := rule s.d s.c (s.y % 2)
  if r.2.2 then ⟨r.1, r.2.1, T s.z, T s.y⟩ else ⟨r.1, r.2.1, T s.y, T s.z⟩

def Inv (s : St) : Prop := (s.z : ℤ) = 3 ^ s.d * s.y + s.c

theorem odd_three_pow (d : ℕ) : ∃ Q : ℤ, (3 : ℤ) ^ d = 2 * Q + 1 := by
  obtain ⟨Q, hQ⟩ := Odd.pow (n := d) (by decide : Odd (3 : ℤ))
  exact ⟨Q, hQ⟩

theorem step_inv (s : St) (h : Inv s) : Inv (step s) := by
  obtain ⟨d, c, y, z⟩ := s
  unfold Inv at h ⊢
  simp only at h
  obtain ⟨Q, hQ⟩ := odd_three_pow d
  have hz : (z : ℤ) = 2 * (Q * y) + y + c := by rw [h, hQ]; ring
  unfold step rule
  simp only
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy
  · have ty := T_even hy
    by_cases hc : c % 2 = 0
    · have hz2 : z % 2 = 0 := by omega
      have tz := T_even hz2
      simp only [hc, hy, if_true, Bool.false_eq_true, if_false]
      rw [ty, tz]
      have e1 : ((z / 2 : ℕ) : ℤ) * 2 = z := by omega
      have e2 : ((y / 2 : ℕ) : ℤ) * 2 = y := by omega
      have e3 : c / 2 * 2 = c := by omega
      have : ((z / 2 : ℕ) : ℤ) * 2 = (3 ^ d * ((y / 2 : ℕ) : ℤ) + c / 2) * 2 := by
        rw [e1, add_mul, mul_assoc, e2, e3, h]
      exact mul_right_cancel₀ two_ne_zero this
    · have hz2 : z % 2 = 1 := by omega
      have tz := T_odd hz2
      simp only [hc, hy, if_true, Bool.false_eq_true, if_false]
      rw [ty, tz]
      have e1 : (((3 * z + 1) / 2 : ℕ) : ℤ) * 2 = 3 * z + 1 := by omega
      have e2 : ((y / 2 : ℕ) : ℤ) * 2 = y := by omega
      have e3 : (3 * c + 1) / 2 * 2 = 3 * c + 1 := by omega
      have : (((3 * z + 1) / 2 : ℕ) : ℤ) * 2
          = (3 ^ (d + 1) * ((y / 2 : ℕ) : ℤ) + (3 * c + 1) / 2) * 2 := by
        rw [e1, add_mul, mul_assoc, e2, e3, h, pow_succ]; ring
      exact mul_right_cancel₀ two_ne_zero this
  · have ty := T_odd hy
    by_cases hc : c % 2 = 0
    · have hz2 : z % 2 = 1 := by omega
      have tz := T_odd hz2
      simp only [hc, hy, if_true, Bool.false_eq_true, if_false, one_ne_zero]
      rw [ty, tz]
      have e1 : (((3 * z + 1) / 2 : ℕ) : ℤ) * 2 = 3 * z + 1 := by omega
      have e2 : (((3 * y + 1) / 2 : ℕ) : ℤ) * 2 = 3 * y + 1 := by omega
      have e3 : (3 * c + 1 - 3 ^ d) / 2 * 2 = 3 * c + 1 - 3 ^ d := by rw [hQ]; omega
      have : (((3 * z + 1) / 2 : ℕ) : ℤ) * 2
          = (3 ^ d * (((3 * y + 1) / 2 : ℕ) : ℤ) + (3 * c + 1 - 3 ^ d) / 2) * 2 := by
        rw [e1, add_mul, mul_assoc, e2, e3, h]; ring
      exact mul_right_cancel₀ two_ne_zero this
    · have hz2 : z % 2 = 0 := by omega
      have tz := T_even hz2
      by_cases hd : d = 0
      · subst hd
        simp only [hc, hy, if_true, if_false, one_ne_zero]
        rw [ty, tz]
        simp only [pow_zero, one_mul] at h ⊢
        have e1 : ((z / 2 : ℕ) : ℤ) * 2 = z := by omega
        have e2 : (((3 * y + 1) / 2 : ℕ) : ℤ) * 2 = 3 * y + 1 := by omega
        have e3 : (1 - 3 * c) / 2 * 2 = 1 - 3 * c := by omega
        have : (((3 * y + 1) / 2 : ℕ) : ℤ) * 2
            = (3 ^ 1 * ((z / 2 : ℕ) : ℤ) + (1 - 3 * c) / 2) * 2 := by
          rw [e2, add_mul, mul_assoc, e1, e3, h]; ring
        exact mul_right_cancel₀ two_ne_zero this
      · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        simp only [hc, hy, if_true, if_false, one_ne_zero, Nat.add_one_ne_zero,
          Bool.false_eq_true, Nat.add_sub_cancel]
        rw [ty, tz]
        obtain ⟨Q', hQ'⟩ := odd_three_pow d'
        have e1 : ((z / 2 : ℕ) : ℤ) * 2 = z := by omega
        have e2 : (((3 * y + 1) / 2 : ℕ) : ℤ) * 2 = 3 * y + 1 := by omega
        have e3 : (c - 3 ^ d') / 2 * 2 = c - 3 ^ d' := by rw [hQ']; omega
        have : ((z / 2 : ℕ) : ℤ) * 2
            = (3 ^ d' * (((3 * y + 1) / 2 : ℕ) : ℤ) + (c - 3 ^ d') / 2) * 2 := by
          rw [e1, add_mul, mul_assoc, e2, e3, h, pow_succ]; ring
        exact mul_right_cancel₀ two_ne_zero this

/-- The members after one step are `T` of the members, possibly swapped. -/
theorem step_members (s : St) :
    ((step s).y = T s.y ∧ (step s).z = T s.z) ∨ ((step s).y = T s.z ∧ (step s).z = T s.y) := by
  unfold step
  dsimp only
  split_ifs
  · right; exact ⟨rfl, rfl⟩
  · left; exact ⟨rfl, rfl⟩

theorem inv_iter (s : St) (h : Inv s) (t : ℕ) :
    Inv (step^[t] s) ∧
      (((step^[t] s).y = T^[t] s.y ∧ (step^[t] s).z = T^[t] s.z) ∨
        ((step^[t] s).y = T^[t] s.z ∧ (step^[t] s).z = T^[t] s.y)) := by
  induction t with
  | zero => exact ⟨h, Or.inl ⟨rfl, rfl⟩⟩
  | succ t ih =>
    obtain ⟨hi, hm⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    refine ⟨step_inv _ hi, ?_⟩
    rcases step_members (step^[t] s) with ⟨a, b⟩ | ⟨a, b⟩ <;>
      rcases hm with ⟨c, e⟩ | ⟨c, e⟩
    · left; rw [a, b, c, e]; exact ⟨rfl, rfl⟩
    · right; rw [a, b, c, e]; exact ⟨rfl, rfl⟩
    · right; rw [a, b, c, e]; exact ⟨rfl, rfl⟩
    · left; rw [a, b, c, e]; exact ⟨rfl, rfl⟩

/-- **Absorption.** Reaching state `(0,0)` at time `t` merges the two orbits at time `t`. -/
theorem merge_of_absorbed (s : St) (h : Inv s) (t : ℕ)
    (hd : (step^[t] s).d = 0) (hc : (step^[t] s).c = 0) : T^[t] s.y = T^[t] s.z := by
  obtain ⟨hi, hm⟩ := inv_iter s h t
  unfold Inv at hi
  rw [hd, hc] at hi
  simp only [pow_zero, one_mul, add_zero, Nat.cast_inj] at hi
  rcases hm with ⟨a, b⟩ | ⟨a, b⟩
  · rw [← a, ← b, hi]
  · rw [← a, ← b, hi]

/-! ## Residue classes: the run is fixed by `y₀, z₀ mod 2^t` -/

theorem T_mod {n n' k : ℕ} (h : n % 2 ^ (k + 1) = n' % 2 ^ (k + 1)) :
    T n % 2 ^ k = T n' % 2 ^ k := by
  set M := 2 ^ k with hM
  have hk : (2 : ℕ) ^ (k + 1) = 2 * M := by rw [hM]; ring
  rw [hk] at h
  have hMpos : 0 < M := by positivity
  have dn := Nat.div_add_mod n (2 * M)
  have dn' := Nat.div_add_mod n' (2 * M)
  set q := n / (2 * M)
  set q' := n' / (2 * M)
  set r := n % (2 * M)
  have hr : r = n' % (2 * M) := h
  have e1 : 2 * M * q = 2 * (M * q) := by ring
  have e2 : 2 * M * q' = 2 * (M * q') := by ring
  rcases Nat.mod_two_eq_zero_or_one r with hr2 | hr2
  · have hn : n % 2 = 0 := by omega
    have hn' : n' % 2 = 0 := by omega
    rw [T_even hn, T_even hn', show n / 2 = r / 2 + M * q by omega,
      show n' / 2 = r / 2 + M * q' by omega, Nat.add_mul_mod_self_left,
      Nat.add_mul_mod_self_left]
  · have hn : n % 2 = 1 := by omega
    have hn' : n' % 2 = 1 := by omega
    have e3 : M * (3 * q) = 3 * (M * q) := by ring
    have e4 : M * (3 * q') = 3 * (M * q') := by ring
    rw [T_odd hn, T_odd hn', show (3 * n + 1) / 2 = (3 * r + 1) / 2 + M * (3 * q) by omega,
      show (3 * n' + 1) / 2 = (3 * r + 1) / 2 + M * (3 * q') by omega,
      Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]

theorem mod_two_of_mod_pow {a b j : ℕ} (hj : 1 ≤ j) (h : a % 2 ^ j = b % 2 ^ j) :
    a % 2 = b % 2 := by
  have hd : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
  rw [← Nat.mod_mod_of_dvd a hd, ← Nat.mod_mod_of_dvd b hd, h]

theorem rule_congr_aux (s s' : St) (t : ℕ) (hd : s.d = s'.d) (hc : s.c = s'.c)
    (hy : s.y % 2 ^ t = s'.y % 2 ^ t) (hz : s.z % 2 ^ t = s'.z % 2 ^ t) :
    ∀ i, i ≤ t → (step^[i] s).d = (step^[i] s').d ∧ (step^[i] s).c = (step^[i] s').c ∧
      (step^[i] s).y % 2 ^ (t - i) = (step^[i] s').y % 2 ^ (t - i) ∧
      (step^[i] s).z % 2 ^ (t - i) = (step^[i] s').z % 2 ^ (t - i) := by
  intro i
  induction i with
  | zero => intro _; exact ⟨hd, hc, hy, hz⟩
  | succ i ih =>
    intro hi
    obtain ⟨a, b, c, e⟩ := ih (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    set u := step^[i] s
    set u' := step^[i] s'
    have ht : t - i = (t - (i + 1)) + 1 := by omega
    rw [ht] at c e
    have py : u.y % 2 = u'.y % 2 := mod_two_of_mod_pow (by omega) c
    have hr : rule u.d u.c (u.y % 2) = rule u'.d u'.c (u'.y % 2) := by rw [a, b, py]
    unfold step
    simp only [hr]
    split_ifs
    · exact ⟨rfl, rfl, T_mod e, T_mod c⟩
    · exact ⟨rfl, rfl, T_mod c, T_mod e⟩

/-- **Class form.** The `(d,c)` run for `t` steps depends only on `(d₀, c₀)` and on the
residues of `y₀, z₀` modulo `2^t`. -/
theorem rule_congr (s s' : St) (t : ℕ) (hd : s.d = s'.d) (hc : s.c = s'.c)
    (hy : s.y % 2 ^ t = s'.y % 2 ^ t) (hz : s.z % 2 ^ t = s'.z % 2 ^ t) (i : ℕ) (hi : i ≤ t) :
    (step^[i] s).d = (step^[i] s').d ∧ (step^[i] s).c = (step^[i] s').c :=
  let h := rule_congr_aux s s' t hd hc hy hz i hi
  ⟨h.1, h.2.1⟩

/-! ## The (2;1,4) tower -/

/-- `2^j q - 1` climbs `j` odd steps to `3^j q - 1`. -/
theorem T_iter_climb (j : ℕ) : ∀ q : ℕ, 1 ≤ q → T^[j] (2 ^ j * q - 1) = 3 ^ j * q - 1 := by
  induction j with
  | zero => intro q _; simp
  | succ j ih =>
    intro q hq
    have hp : 1 ≤ 2 ^ j * q := Nat.one_le_iff_ne_zero.2 (by positivity)
    have s1 : 2 ^ (j + 1) * q = 2 * (2 ^ j * q) := by ring
    have s2 : 2 ^ j * (3 * q) = 3 * (2 ^ j * q) := by ring
    have h1 : (2 ^ (j + 1) * q - 1) % 2 = 1 := by rw [s1]; omega
    rw [Function.iterate_succ_apply, T_odd h1,
      show (3 * (2 ^ (j + 1) * q - 1) + 1) / 2 = 2 ^ j * (3 * q) - 1 by rw [s1, s2]; omega,
      ih (3 * q) (by omega)]
    rw [pow_succ]; ring_nf

theorem T_four (k : ℕ) : T^[4] (4 * (10 + 144 * k) - 1) = 4 * (243 * k + 17) - 1 := by
  have a1 : T (4 * (10 + 144 * k) - 1) = 59 + 864 * k := by rw [T_odd (by omega)]; omega
  have a2 : T (59 + 864 * k) = 89 + 1296 * k := by rw [T_odd (by omega)]; omega
  have a3 : T (89 + 1296 * k) = 134 + 1944 * k := by rw [T_odd (by omega)]; omega
  have a4 : T (134 + 1944 * k) = 4 * (243 * k + 17) - 1 := by rw [T_even (by omega)]; omega
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, a1, a2, a3, a4]

/-- The start state `(1, 2, x₁, x)` of the tower jump. -/
def start (h w : ℕ) : St := ⟨1, 2, 3 ^ (h + 1) * w - 1, 3 ^ (h + 2) * w - 1⟩

theorem start_inv (h w : ℕ) (hw : 1 ≤ w) : Inv (start h w) := by
  unfold Inv start
  simp only
  have p1 : 1 ≤ 3 ^ (h + 1) * w := Nat.one_le_iff_ne_zero.2 (by positivity)
  have p2 : 1 ≤ 3 ^ (h + 2) * w := Nat.one_le_iff_ne_zero.2 (by positivity)
  push_cast [Nat.cast_sub p1, Nat.cast_sub p2]
  ring

/-- **Tower jump at every height.** With `B = 10+144k`, `243k+17 = 2^h w` and `E = h+2`
(so `E-1 = h+1`): if the pair chain from `(1, 2, 3^(h+1)w-1, 3^E w-1)` reaches `(0,0)` within
`b` steps, then `T^(4+E+b)(4B-1) = T^(E-1+b)(2^(E-1)w-1)` and `0 < 2^(E-1)w-1 < 4B-1`.
So `4B-1` is joined to a smaller positive integer, and it is not a component minimum. -/
theorem tower_jump (k h w b : ℕ) (hw : 243 * k + 17 = 2 ^ h * w)
    (habs : ∃ t ≤ b, (step^[t] (start h w)).d = 0 ∧ (step^[t] (start h w)).c = 0) :
    T^[4 + (h + 2) + b] (4 * (10 + 144 * k) - 1) = T^[(h + 1) + b] (2 ^ (h + 1) * w - 1) ∧
      0 < 2 ^ (h + 1) * w - 1 ∧ 2 ^ (h + 1) * w - 1 < 4 * (10 + 144 * k) - 1 := by
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0, mul_zero] at hw; omega
    · exact h0
  have e2 : 2 ^ (h + 1) * w = 2 * (243 * k + 17) := by rw [hw, pow_succ]; ring
  refine ⟨?_, by omega, by omega⟩
  obtain ⟨t, htb, hd, hc⟩ := habs
  have hm := merge_of_absorbed (start h w) (start_inv h w hw1) t hd hc
  simp only [start] at hm
  have hU : 4 * (243 * k + 17) - 1 = 2 ^ (h + 2) * w - 1 := by
    rw [show 2 ^ (h + 2) * w = 4 * (2 ^ h * w) by ring, hw]
  rw [show 4 + (h + 2) + b = (b - t) + t + (h + 2) + 4 by omega,
    show (h + 1) + b = (b - t) + t + (h + 1) by omega,
    Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
    T_four, hU, T_iter_climb (h + 2) w hw1, Function.iterate_add_apply,
    Function.iterate_add_apply, T_iter_climb (h + 1) w hw1, hm]

end PairChainTowerJump

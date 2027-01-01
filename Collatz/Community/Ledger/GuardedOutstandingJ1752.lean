set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1752.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1752, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1752 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1752.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1752

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      have e : m + 1 + k = (m + k) + 1 := by omega
      rw [e, iter_succ, ih, ← iter_succ]

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [h, iter_add, ih]
      rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  have h : 2 * t + 1 = 1 + 2 * t := by omega
  rw [h, iter_add, iter_one_even]
  rfl

theorem iter_one_eq (s : Nat) :
    iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : s = 2 * (s / 2) := by omega
    rw [hs, iter_one_even]
    simp [h]
  · have hs : s = 2 * (s / 2) + 1 := by omega
    rw [hs, iter_one_odd]
    simp [h]

/-- Opposite-parity arrivals at 1 never meet at equal clocks. -/
theorem never_meet_of_arrivals {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1) (hpar : a % 2 ≠ b % 2) :
    ∀ k, iter k x ≠ iter k y := by
  intro k hk
  have hK : iter (a + b + k) x = iter (a + b + k) y := by
    calc iter (a + b + k) x = iter (a + b) (iter k x) := iter_add (a + b) k x
      _ = iter (a + b) (iter k y) := by rw [hk]
      _ = iter (a + b + k) y := (iter_add (a + b) k y).symm
  have ex : iter (a + b + k) x = iter (b + k) 1 := by
    have e : a + b + k = (b + k) + a := by omega
    rw [e, iter_add, hx]
  have ey : iter (a + b + k) y = iter (a + k) 1 := by
    have e : a + b + k = (a + k) + b := by omega
    rw [e, iter_add, hy]
  rw [ex, ey, iter_one_eq, iter_one_eq] at hK
  have hpar' : (b + k) % 2 ≠ (a + k) % 2 := by omega
  by_cases hb : (b + k) % 2 = 0 <;> by_cases ha : (a + k) % 2 = 0 <;>
    simp [hb, ha] at hK
  · exact hpar' (by rw [hb, ha])
  · exact hpar' (by omega)

/-- Explicit-hinv Q transfer from unequal-clock meeting at 1. -/
theorem q_of_arrivals {P : Nat → Prop} {x y a b : Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    (hx : iter a x = 1) (hy : iter b y = 1) : P x ↔ P y := by
  have key : ∀ (k n : Nat), P n ↔ P (iter k n) := by
    intro k
    induction k with
    | zero => intro n; exact Iff.rfl
    | succ k ih =>
        intro n
        exact (ih n).trans (hinv (iter k n))
  exact (key a x).trans (by rw [hx, ← hy]; exact (key b y).symm)










/-- Cell 0 at j = 1752: u = 0 + 1752*2 = 3504, B = 2018386, arrivals 94/143. -/
theorem cell0_arrivals :
    iter 94 2018386 = 1 ∧ iter 143 18165473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2018386 ↔ P 18165473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2018386 ≠ iter k 18165473 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1752: u = 1 + 1752*4 = 7009, B = 4037266, arrivals 65/149. -/
theorem cell1_arrivals :
    iter 65 4037266 = 1 ∧ iter 149 36335393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4037266 ↔ P 36335393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 148, value 2. -/
theorem cell1_meet : iter 148 4037266 = iter 148 36335393 := by
  decide +kernel
/-- Cell 2 at j = 1752: u = 7 + 1752*8 = 14023, B = 8077330, arrivals 66/215. -/
theorem cell2_arrivals :
    iter 66 8077330 = 1 ∧ iter 215 72695969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8077330 ↔ P 72695969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8077330 ≠ iter k 72695969 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1752: u = 11 + 1752*16 = 28043, B = 16152850, arrivals 151/216. -/
theorem cell3_arrivals :
    iter 151 16152850 = 1 ∧ iter 216 145375649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16152850 ↔ P 145375649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16152850 ≠ iter k 145375649 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1752: u = 19 + 1752*32 = 56083, B = 32303890, arrivals 152/171. -/
theorem cell4_arrivals :
    iter 152 32303890 = 1 ∧ iter 171 290735009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32303890 ↔ P 290735009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 32303890 ≠ iter k 290735009 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1752: u = 3 + 1752*64 = 112131, B = 64587538, arrivals 134/134. -/
theorem cell5_arrivals :
    iter 134 64587538 = 1 ∧ iter 134 581287841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64587538 ↔ P 581287841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 38, value 7373549. -/
theorem cell5_meet : iter 38 64587538 = iter 38 581287841 := by
  decide +kernel
/-- Cell 6 at j = 1752: u = 99 + 1752*128 = 224355, B = 129228562, arrivals 165/165. -/
theorem cell6_arrivals :
    iter 165 129228562 = 1 ∧ iter 165 1163057057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129228562 ↔ P 1163057057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 4093490. -/
theorem cell6_meet : iter 24 129228562 = iter 24 1163057057 := by
  decide +kernel
/-- Cell 7 at j = 1752: u = 35 + 1752*256 = 448547, B = 258363154, arrivals 128/128. -/
theorem cell7_arrivals :
    iter 128 258363154 = 1 ∧ iter 128 2325268385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258363154 ↔ P 2325268385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 25865489. -/
theorem cell7_meet : iter 16 258363154 = iter 16 2325268385 := by
  decide +kernel
/-- Cell 8 at j = 1752: u = 419 + 1752*512 = 897443, B = 516927250, arrivals 175/175. -/
theorem cell8_arrivals :
    iter 175 516927250 = 1 ∧ iter 175 4652345249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516927250 ↔ P 4652345249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 38813321. -/
theorem cell8_meet : iter 18 516927250 = iter 18 4652345249 := by
  decide +kernel
/-- Cell 9 at j = 1752: u = 675 + 1752*1024 = 1794723, B = 1033760530, arrivals 130/130. -/
theorem cell9_arrivals :
    iter 130 1033760530 = 1 ∧ iter 130 9303844769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1033760530 ↔ P 9303844769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 33, value 5180483. -/
theorem cell9_meet : iter 33 1033760530 = iter 33 9303844769 := by
  decide +kernel
/-- Cell 10 at j = 1752: u = 163 + 1752*2048 = 3588259, B = 2066837266, arrivals 177/104. -/
theorem cell10_arrivals :
    iter 177 2066837266 = 1 ∧ iter 104 18601535393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2066837266 ↔ P 18601535393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2066837266 ≠ iter k 18601535393 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1752: u = 1187 + 1752*4096 = 7177379, B = 4134170386, arrivals 154/140. -/
theorem cell11_arrivals :
    iter 154 4134170386 = 1 ∧ iter 140 37207533473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4134170386 ↔ P 37207533473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 153, value 2. -/
theorem cell11_meet : iter 153 4134170386 = iter 153 37207533473 := by
  decide +kernel
/-- Cell 12 at j = 1752: u = 7331 + 1752*8192 = 14359715, B = 8271195922, arrivals 95/187. -/
theorem cell12_arrivals :
    iter 95 8271195922 = 1 ∧ iter 187 74440763297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8271195922 ↔ P 74440763297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 186, value 2. -/
theorem cell12_meet : iter 186 8271195922 = iter 186 74440763297 := by
  decide +kernel
/-- Cell 13 at j = 1752: u = 3235 + 1752*16384 = 28708003, B = 16535809810, arrivals 142/180. -/
theorem cell13_arrivals :
    iter 142 16535809810 = 1 ∧ iter 180 148822288289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16535809810 ↔ P 148822288289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 179, value 2. -/
theorem cell13_meet : iter 179 16535809810 = iter 179 148822288289 := by
  decide +kernel
/-- Cell 14 at j = 1752: u = 11427 + 1752*32768 = 57420963, B = 33074474770, arrivals 143/143. -/
theorem cell14_arrivals :
    iter 143 33074474770 = 1 ∧ iter 143 297670272929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33074474770 ↔ P 297670272929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 103, value 2342. -/
theorem cell14_meet : iter 103 33074474770 = iter 103 297670272929 := by
  decide +kernel
/-- Cell 16 at j = 1752: u = 27811 + 1752*131072 = 229665955, B = 132287590162, arrivals 159/159. -/
theorem cell16_arrivals :
    iter 159 132287590162 = 1 ∧ iter 159 1190588311457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132287590162 ↔ P 1190588311457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 145, value 602. -/
theorem cell16_meet : iter 145 132287590162 = iter 145 1190588311457 := by
  decide +kernel
/-- Cell 17 at j = 1752: u = 224419 + 1752*262144 = 459500707, B = 264672407314, arrivals 222/222. -/
theorem cell17_arrivals :
    iter 222 264672407314 = 1 ∧ iter 222 2382051665825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264672407314 ↔ P 2382051665825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 65, value 13293497. -/
theorem cell17_meet : iter 65 264672407314 = iter 65 2382051665825 := by
  decide +kernel
/-- Cell 18 at j = 1752: u = 93347 + 1752*524288 = 918645923, B = 529140051730, arrivals 161/112. -/
theorem cell18_arrivals :
    iter 161 529140051730 = 1 ∧ iter 112 4762260465569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529140051730 ↔ P 4762260465569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 529140051730 ≠ iter k 4762260465569 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1752: u = 409824419 + 1752*452984832 = 794039250083, B = 457366608047890, arrivals 236/236. -/
theorem cell28_arrivals :
    iter 236 457366608047890 = 1 ∧ iter 236 4116299472431009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457366608047890 ↔ P 4116299472431009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 241734407987. -/
theorem cell28_meet : iter 41 457366608047890 = iter 41 4116299472431009 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1752: [0, 2, 3, 4, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2018386 ≠ iter k 18165473 ∧
    iter k 8077330 ≠ iter k 72695969 ∧
    iter k 16152850 ≠ iter k 145375649 ∧
    iter k 32303890 ≠ iter k 290735009 ∧
    iter k 2066837266 ≠ iter k 18601535393 ∧
    iter k 529140051730 ≠ iter k 4762260465569 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1752

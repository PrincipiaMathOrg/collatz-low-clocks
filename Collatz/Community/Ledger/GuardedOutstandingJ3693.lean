set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3693.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3693, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3693 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3693.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3693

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










/-- Cell 0 at j = 3693: u = 0 + 3693*2 = 7386, B = 4254418, arrivals 73/73. -/
theorem cell0_arrivals :
    iter 73 4254418 = 1 ∧ iter 73 38289761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4254418 ↔ P 38289761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 48, value 1424. -/
theorem cell0_meet : iter 48 4254418 = iter 48 38289761 := by
  decide +kernel
/-- Cell 1 at j = 3693: u = 1 + 3693*4 = 14773, B = 8509330, arrivals 223/74. -/
theorem cell1_arrivals :
    iter 223 8509330 = 1 ∧ iter 74 76583969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8509330 ↔ P 76583969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8509330 ≠ iter k 76583969 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3693: u = 7 + 3693*8 = 29551, B = 17021458, arrivals 132/159. -/
theorem cell2_arrivals :
    iter 132 17021458 = 1 ∧ iter 159 153193121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17021458 ↔ P 153193121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17021458 ≠ iter k 153193121 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3693: u = 11 + 3693*16 = 59099, B = 34041106, arrivals 114/76. -/
theorem cell3_arrivals :
    iter 114 34041106 = 1 ∧ iter 76 306369953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34041106 ↔ P 306369953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 113, value 2. -/
theorem cell3_meet : iter 113 34041106 = iter 113 306369953 := by
  decide +kernel
/-- Cell 4 at j = 3693: u = 19 + 3693*32 = 118195, B = 68080402, arrivals 107/218. -/
theorem cell4_arrivals :
    iter 107 68080402 = 1 ∧ iter 218 612723617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68080402 ↔ P 612723617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 68080402 ≠ iter k 612723617 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3693: u = 3 + 3693*64 = 236355, B = 136140562, arrivals 162/105. -/
theorem cell5_arrivals :
    iter 162 136140562 = 1 ∧ iter 105 1225265057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136140562 ↔ P 1225265057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 136140562 ≠ iter k 1225265057 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3693: u = 99 + 3693*128 = 472803, B = 272334610, arrivals 106/98. -/
theorem cell6_arrivals :
    iter 106 272334610 = 1 ∧ iter 98 2451011489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272334610 ↔ P 2451011489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 105, value 2. -/
theorem cell6_meet : iter 105 272334610 = iter 105 2451011489 := by
  decide +kernel
/-- Cell 7 at j = 3693: u = 35 + 3693*256 = 945443, B = 544575250, arrivals 107/183. -/
theorem cell7_arrivals :
    iter 107 544575250 = 1 ∧ iter 183 4901177249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544575250 ↔ P 4901177249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 182, value 2. -/
theorem cell7_meet : iter 182 544575250 = iter 182 4901177249 := by
  decide +kernel
/-- Cell 8 at j = 3693: u = 419 + 3693*512 = 1891235, B = 1089351442, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 1089351442 = 1 ∧ iter 100 9804162977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1089351442 ↔ P 9804162977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 6470003. -/
theorem cell8_meet : iter 28 1089351442 = iter 28 9804162977 := by
  decide +kernel
/-- Cell 9 at j = 3693: u = 675 + 3693*1024 = 3782307, B = 2178608914, arrivals 166/223. -/
theorem cell9_arrivals :
    iter 166 2178608914 = 1 ∧ iter 223 19607480225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2178608914 ↔ P 19607480225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2178608914 ≠ iter k 19607480225 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3693: u = 163 + 3693*2048 = 7563427, B = 4356534034, arrivals 83/140. -/
theorem cell10_arrivals :
    iter 83 4356534034 = 1 ∧ iter 140 39208806305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4356534034 ↔ P 39208806305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4356534034 ≠ iter k 39208806305 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3693: u = 1187 + 3693*4096 = 15127715, B = 8713563922, arrivals 233/149. -/
theorem cell11_arrivals :
    iter 233 8713563922 = 1 ∧ iter 149 78422075297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8713563922 ↔ P 78422075297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 232, value 2. -/
theorem cell11_meet : iter 232 8713563922 = iter 232 78422075297 := by
  decide +kernel
/-- Cell 12 at j = 3693: u = 7331 + 3693*8192 = 30260387, B = 17429982994, arrivals 169/245. -/
theorem cell12_arrivals :
    iter 169 17429982994 = 1 ∧ iter 245 156869846945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17429982994 ↔ P 156869846945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 244, value 2. -/
theorem cell12_meet : iter 244 17429982994 = iter 244 156869846945 := by
  decide +kernel
/-- Cell 13 at j = 3693: u = 3235 + 3693*16384 = 60509347, B = 34853383954, arrivals 113/189. -/
theorem cell13_arrivals :
    iter 113 34853383954 = 1 ∧ iter 189 313680455585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34853383954 ↔ P 313680455585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 188, value 2. -/
theorem cell13_meet : iter 188 34853383954 = iter 188 313680455585 := by
  decide +kernel
/-- Cell 14 at j = 3693: u = 11427 + 3693*32768 = 121023651, B = 69709623058, arrivals 198/117. -/
theorem cell14_arrivals :
    iter 198 69709623058 = 1 ∧ iter 117 627386607521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69709623058 ↔ P 627386607521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 69709623058 ≠ iter k 627386607521 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3693: u = 27811 + 3693*131072 = 484076707, B = 278828183314, arrivals 173/192. -/
theorem cell16_arrivals :
    iter 173 278828183314 = 1 ∧ iter 192 2509453649825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278828183314 ↔ P 2509453649825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 278828183314 ≠ iter k 2509453649825 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3693: u = 224419 + 3693*262144 = 968322211, B = 557753593618, arrivals 193/155. -/
theorem cell17_arrivals :
    iter 193 557753593618 = 1 ∧ iter 155 5019782342561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557753593618 ↔ P 5019782342561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 192, value 2. -/
theorem cell17_meet : iter 192 557753593618 = iter 192 5019782342561 := by
  decide +kernel
/-- Cell 18 at j = 3693: u = 93347 + 3693*524288 = 1936288931, B = 1115302424338, arrivals 240/240. -/
theorem cell18_arrivals :
    iter 240 1115302424338 = 1 ∧ iter 240 10037721819041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1115302424338 ↔ P 10037721819041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 87, value 788636. -/
theorem cell18_meet : iter 87 1115302424338 = iter 87 10037721819041 := by
  decide +kernel
/-- Cell 28 at j = 3693: u = 409824419 + 3693*452984832 = 1673282808995, B = 963810897981202, arrivals 207/275. -/
theorem cell28_arrivals :
    iter 207 963810897981202 = 1 ∧ iter 275 8674298081830817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 963810897981202 ↔ P 8674298081830817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 274, value 2. -/
theorem cell28_meet : iter 274 963810897981202 = iter 274 8674298081830817 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3693: [1, 2, 4, 5, 9, 10, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8509330 ≠ iter k 76583969 ∧
    iter k 17021458 ≠ iter k 153193121 ∧
    iter k 68080402 ≠ iter k 612723617 ∧
    iter k 136140562 ≠ iter k 1225265057 ∧
    iter k 2178608914 ≠ iter k 19607480225 ∧
    iter k 4356534034 ≠ iter k 39208806305 ∧
    iter k 69709623058 ≠ iter k 627386607521 ∧
    iter k 278828183314 ≠ iter k 2509453649825 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3693

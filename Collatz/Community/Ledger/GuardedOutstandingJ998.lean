set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 998.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 998, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 998 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 998.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ998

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










/-- Cell 0 at j = 998: u = 0 + 998*2 = 1996, B = 1149778, arrivals 125/106. -/
theorem cell0_arrivals :
    iter 125 1149778 = 1 ∧ iter 106 10348001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1149778 ↔ P 10348001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1149778 ≠ iter k 10348001 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 998: u = 1 + 998*4 = 3993, B = 2300050, arrivals 99/126. -/
theorem cell1_arrivals :
    iter 99 2300050 = 1 ∧ iter 126 20700449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2300050 ↔ P 20700449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2300050 ≠ iter k 20700449 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 998: u = 7 + 998*8 = 7991, B = 4602898, arrivals 70/127. -/
theorem cell2_arrivals :
    iter 70 4602898 = 1 ∧ iter 127 41426081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4602898 ↔ P 41426081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4602898 ≠ iter k 41426081 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 998: u = 11 + 998*16 = 15979, B = 9203986, arrivals 185/109. -/
theorem cell3_arrivals :
    iter 185 9203986 = 1 ∧ iter 109 82835873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9203986 ↔ P 82835873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 184, value 2. -/
theorem cell3_meet : iter 184 9203986 = iter 184 82835873 := by
  decide +kernel
/-- Cell 4 at j = 998: u = 19 + 998*32 = 31955, B = 18406162, arrivals 121/121. -/
theorem cell4_arrivals :
    iter 121 18406162 = 1 ∧ iter 121 165655457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18406162 ↔ P 165655457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 42, value 43778. -/
theorem cell4_meet : iter 42 18406162 = iter 42 165655457 := by
  decide +kernel
/-- Cell 5 at j = 998: u = 3 + 998*64 = 63875, B = 36792082, arrivals 130/130. -/
theorem cell5_arrivals :
    iter 130 36792082 = 1 ∧ iter 130 331128737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36792082 ↔ P 331128737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 2071892. -/
theorem cell5_meet : iter 20 36792082 = iter 20 331128737 := by
  decide +kernel
/-- Cell 6 at j = 998: u = 99 + 998*128 = 127843, B = 73637650, arrivals 104/207. -/
theorem cell6_arrivals :
    iter 104 73637650 = 1 ∧ iter 207 662738849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73637650 ↔ P 662738849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 73637650 ≠ iter k 662738849 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 998: u = 35 + 998*256 = 255523, B = 147181330, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 147181330 = 1 ∧ iter 151 1324631969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147181330 ↔ P 1324631969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 36, value 92198. -/
theorem cell7_meet : iter 36 147181330 = iter 36 1324631969 := by
  decide +kernel
/-- Cell 8 at j = 998: u = 419 + 998*512 = 511395, B = 294563602, arrivals 125/114. -/
theorem cell8_arrivals :
    iter 125 294563602 = 1 ∧ iter 114 2651072417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294563602 ↔ P 2651072417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 294563602 ≠ iter k 2651072417 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 998: u = 675 + 998*1024 = 1022627, B = 589033234, arrivals 153/129. -/
theorem cell9_arrivals :
    iter 153 589033234 = 1 ∧ iter 129 5301299105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589033234 ↔ P 5301299105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 152, value 2. -/
theorem cell9_meet : iter 152 589033234 = iter 152 5301299105 := by
  decide +kernel
/-- Cell 10 at j = 998: u = 163 + 998*2048 = 2044067, B = 1177382674, arrivals 108/214. -/
theorem cell10_arrivals :
    iter 108 1177382674 = 1 ∧ iter 214 10596444065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1177382674 ↔ P 10596444065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 213, value 2. -/
theorem cell10_meet : iter 213 1177382674 = iter 213 10596444065 := by
  decide +kernel
/-- Cell 11 at j = 998: u = 1187 + 998*4096 = 4088995, B = 2355261202, arrivals 109/136. -/
theorem cell11_arrivals :
    iter 109 2355261202 = 1 ∧ iter 136 21197350817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2355261202 ↔ P 21197350817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2355261202 ≠ iter k 21197350817 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 998: u = 7331 + 998*8192 = 8182947, B = 4713377554, arrivals 118/118. -/
theorem cell12_arrivals :
    iter 118 4713377554 = 1 ∧ iter 118 42420397985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4713377554 ↔ P 42420397985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 45, value 1401293. -/
theorem cell12_meet : iter 45 4713377554 = iter 45 42420397985 := by
  decide +kernel
/-- Cell 13 at j = 998: u = 3235 + 998*16384 = 16354467, B = 9420173074, arrivals 195/195. -/
theorem cell13_arrivals :
    iter 195 9420173074 = 1 ∧ iter 195 84781557665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9420173074 ↔ P 84781557665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 69, value 2395271. -/
theorem cell13_meet : iter 69 9420173074 = iter 69 84781557665 := by
  decide +kernel
/-- Cell 14 at j = 998: u = 11427 + 998*32768 = 32713891, B = 18843201298, arrivals 223/223. -/
theorem cell14_arrivals :
    iter 223 18843201298 = 1 ∧ iter 223 169588811681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18843201298 ↔ P 169588811681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 81, value 284249. -/
theorem cell14_meet : iter 81 18843201298 = iter 81 169588811681 := by
  decide +kernel
/-- Cell 16 at j = 998: u = 27811 + 998*131072 = 130837667, B = 75362496274, arrivals 136/220. -/
theorem cell16_arrivals :
    iter 136 75362496274 = 1 ∧ iter 220 678262466465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75362496274 ↔ P 678262466465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 219, value 2. -/
theorem cell16_meet : iter 219 75362496274 = iter 219 678262466465 := by
  decide +kernel
/-- Cell 17 at j = 998: u = 224419 + 998*262144 = 261844131, B = 150822219538, arrivals 134/169. -/
theorem cell17_arrivals :
    iter 134 150822219538 = 1 ∧ iter 169 1357399975841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150822219538 ↔ P 1357399975841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 150822219538 ≠ iter k 1357399975841 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 998: u = 93347 + 998*524288 = 523332771, B = 301439676178, arrivals 138/208. -/
theorem cell18_arrivals :
    iter 138 301439676178 = 1 ∧ iter 208 2712957085601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301439676178 ↔ P 2712957085601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 207, value 2. -/
theorem cell18_meet : iter 207 301439676178 = iter 207 2712957085601 := by
  decide +kernel
/-- Cell 28 at j = 998: u = 409824419 + 998*452984832 = 452488686755, B = 260633483570962, arrivals 121/224. -/
theorem cell28_arrivals :
    iter 121 260633483570962 = 1 ∧ iter 224 2345701352138657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260633483570962 ↔ P 2345701352138657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 260633483570962 ≠ iter k 2345701352138657 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 998: [0, 1, 2, 6, 8, 11, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1149778 ≠ iter k 10348001 ∧
    iter k 2300050 ≠ iter k 20700449 ∧
    iter k 4602898 ≠ iter k 41426081 ∧
    iter k 73637650 ≠ iter k 662738849 ∧
    iter k 294563602 ≠ iter k 2651072417 ∧
    iter k 2355261202 ≠ iter k 21197350817 ∧
    iter k 150822219538 ≠ iter k 1357399975841 ∧
    iter k 260633483570962 ≠ iter k 2345701352138657 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ998

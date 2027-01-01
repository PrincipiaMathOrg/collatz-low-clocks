set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3228.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3228, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3228 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3228.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3228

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










/-- Cell 0 at j = 3228: u = 0 + 3228*2 = 6456, B = 3718738, arrivals 114/95. -/
theorem cell0_arrivals :
    iter 114 3718738 = 1 ∧ iter 95 33468641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3718738 ↔ P 33468641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3718738 ≠ iter k 33468641 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3228: u = 1 + 3228*4 = 12913, B = 7437970, arrivals 115/126. -/
theorem cell1_arrivals :
    iter 115 7437970 = 1 ∧ iter 126 66941729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7437970 ↔ P 66941729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7437970 ≠ iter k 66941729 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3228: u = 7 + 3228*8 = 25831, B = 14878738, arrivals 135/173. -/
theorem cell2_arrivals :
    iter 135 14878738 = 1 ∧ iter 173 133908641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14878738 ↔ P 133908641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 172, value 2. -/
theorem cell2_meet : iter 172 14878738 = iter 172 133908641 := by
  decide +kernel
/-- Cell 3 at j = 3228: u = 11 + 3228*16 = 51659, B = 29755666, arrivals 155/98. -/
theorem cell3_arrivals :
    iter 155 29755666 = 1 ∧ iter 98 267800993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29755666 ↔ P 267800993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29755666 ≠ iter k 267800993 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3228: u = 19 + 3228*32 = 103315, B = 59509522, arrivals 99/267. -/
theorem cell4_arrivals :
    iter 99 59509522 = 1 ∧ iter 267 535585697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59509522 ↔ P 535585697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 266, value 2. -/
theorem cell4_meet : iter 266 59509522 = iter 266 535585697 := by
  decide +kernel
/-- Cell 5 at j = 3228: u = 3 + 3228*64 = 206595, B = 118998802, arrivals 100/119. -/
theorem cell5_arrivals :
    iter 100 118998802 = 1 ∧ iter 119 1070989217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118998802 ↔ P 1070989217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 118998802 ≠ iter k 1070989217 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3228: u = 99 + 3228*128 = 413283, B = 238051090, arrivals 101/158. -/
theorem cell6_arrivals :
    iter 101 238051090 = 1 ∧ iter 158 2142459809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238051090 ↔ P 2142459809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 238051090 ≠ iter k 2142459809 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3228: u = 35 + 3228*256 = 826403, B = 476008210, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 476008210 = 1 ∧ iter 121 4284073889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476008210 ↔ P 4284073889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 47654570. -/
theorem cell7_meet : iter 16 476008210 = iter 16 4284073889 := by
  decide +kernel
/-- Cell 8 at j = 3228: u = 419 + 3228*512 = 1653155, B = 952217362, arrivals 103/160. -/
theorem cell8_arrivals :
    iter 103 952217362 = 1 ∧ iter 160 8569956257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 952217362 ↔ P 8569956257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 952217362 ≠ iter k 8569956257 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3228: u = 675 + 3228*1024 = 3306147, B = 1904340754, arrivals 104/104. -/
theorem cell9_arrivals :
    iter 104 1904340754 = 1 ∧ iter 104 17139066785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1904340754 ↔ P 17139066785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 36, value 3578708. -/
theorem cell9_meet : iter 36 1904340754 = iter 36 17139066785 := by
  decide +kernel
/-- Cell 10 at j = 3228: u = 163 + 3228*2048 = 6611107, B = 3807997714, arrivals 105/105. -/
theorem cell10_arrivals :
    iter 105 3807997714 = 1 ∧ iter 105 34271979425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3807997714 ↔ P 34271979425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 71, value 8966. -/
theorem cell10_meet : iter 71 3807997714 = iter 71 34271979425 := by
  decide +kernel
/-- Cell 11 at j = 3228: u = 1187 + 3228*4096 = 13223075, B = 7616491282, arrivals 136/136. -/
theorem cell11_arrivals :
    iter 136 7616491282 = 1 ∧ iter 136 68548421537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7616491282 ↔ P 68548421537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 67855124. -/
theorem cell11_meet : iter 29 7616491282 = iter 29 68548421537 := by
  decide +kernel
/-- Cell 12 at j = 3228: u = 7331 + 3228*8192 = 26451107, B = 15235837714, arrivals 145/248. -/
theorem cell12_arrivals :
    iter 145 15235837714 = 1 ∧ iter 248 137122539425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15235837714 ↔ P 137122539425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15235837714 ≠ iter k 137122539425 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3228: u = 3235 + 3228*16384 = 52890787, B = 30465093394, arrivals 108/257. -/
theorem cell13_arrivals :
    iter 108 30465093394 = 1 ∧ iter 257 274185840545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30465093394 ↔ P 274185840545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30465093394 ≠ iter k 274185840545 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3228: u = 11427 + 3228*32768 = 105786531, B = 60933041938, arrivals 220/220. -/
theorem cell14_arrivals :
    iter 220 60933041938 = 1 ∧ iter 220 548397377441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60933041938 ↔ P 548397377441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 579694772. -/
theorem cell14_meet : iter 40 60933041938 = iter 40 548397377441 := by
  decide +kernel
/-- Cell 16 at j = 3228: u = 27811 + 3228*131072 = 423128227, B = 243721858834, arrivals 141/141. -/
theorem cell16_arrivals :
    iter 141 243721858834 = 1 ∧ iter 141 2193496729505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243721858834 ↔ P 2193496729505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 458011064. -/
theorem cell16_meet : iter 36 243721858834 = iter 36 2193496729505 := by
  decide +kernel
/-- Cell 17 at j = 3228: u = 224419 + 3228*262144 = 846425251, B = 487540944658, arrivals 169/223. -/
theorem cell17_arrivals :
    iter 169 487540944658 = 1 ∧ iter 223 4387868501921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487540944658 ↔ P 4387868501921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 222, value 2. -/
theorem cell17_meet : iter 222 487540944658 = iter 222 4387868501921 := by
  decide +kernel
/-- Cell 18 at j = 3228: u = 93347 + 3228*524288 = 1692495011, B = 974877126418, arrivals 189/197. -/
theorem cell18_arrivals :
    iter 189 974877126418 = 1 ∧ iter 197 8773894137761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 974877126418 ↔ P 8773894137761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 196, value 2. -/
theorem cell18_meet : iter 196 974877126418 = iter 196 8773894137761 := by
  decide +kernel
/-- Cell 28 at j = 3228: u = 409824419 + 3228*452984832 = 1462644862115, B = 842483440578322, arrivals 297/221. -/
theorem cell28_arrivals :
    iter 297 842483440578322 = 1 ∧ iter 221 7582350965204897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 842483440578322 ↔ P 7582350965204897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 296, value 2. -/
theorem cell28_meet : iter 296 842483440578322 = iter 296 7582350965204897 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3228: [0, 1, 3, 5, 6, 8, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3718738 ≠ iter k 33468641 ∧
    iter k 7437970 ≠ iter k 66941729 ∧
    iter k 29755666 ≠ iter k 267800993 ∧
    iter k 118998802 ≠ iter k 1070989217 ∧
    iter k 238051090 ≠ iter k 2142459809 ∧
    iter k 952217362 ≠ iter k 8569956257 ∧
    iter k 15235837714 ≠ iter k 137122539425 ∧
    iter k 30465093394 ≠ iter k 274185840545 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3228

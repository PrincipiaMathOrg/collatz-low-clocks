set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 276.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 276, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 276 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 276.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ276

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










/-- Cell 0 at j = 276: u = 0 + 276*2 = 552, B = 318034, arrivals 158/158. -/
theorem cell0_arrivals :
    iter 158 318034 = 1 ∧ iter 158 2862305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318034 ↔ P 2862305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 78, value 1037. -/
theorem cell0_meet : iter 78 318034 = iter 78 2862305 := by
  decide +kernel
/-- Cell 1 at j = 276: u = 1 + 276*4 = 1105, B = 636562, arrivals 83/86. -/
theorem cell1_arrivals :
    iter 83 636562 = 1 ∧ iter 86 5729057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 636562 ↔ P 5729057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 636562 ≠ iter k 5729057 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 276: u = 7 + 276*8 = 2215, B = 1275922, arrivals 160/198. -/
theorem cell2_arrivals :
    iter 160 1275922 = 1 ∧ iter 198 11483297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1275922 ↔ P 11483297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 197, value 2. -/
theorem cell2_meet : iter 197 1275922 = iter 197 11483297 := by
  decide +kernel
/-- Cell 3 at j = 276: u = 11 + 276*16 = 4427, B = 2550034, arrivals 123/96. -/
theorem cell3_arrivals :
    iter 123 2550034 = 1 ∧ iter 96 22950305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2550034 ↔ P 22950305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2550034 ≠ iter k 22950305 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 276: u = 19 + 276*32 = 8851, B = 5098258, arrivals 59/62. -/
theorem cell4_arrivals :
    iter 59 5098258 = 1 ∧ iter 62 45884321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5098258 ↔ P 45884321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 5098258 ≠ iter k 45884321 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 276: u = 3 + 276*64 = 17667, B = 10176274, arrivals 106/90. -/
theorem cell5_arrivals :
    iter 106 10176274 = 1 ∧ iter 90 91586465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10176274 ↔ P 91586465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 105, value 2. -/
theorem cell5_meet : iter 105 10176274 = iter 105 91586465 := by
  decide +kernel
/-- Cell 6 at j = 276: u = 99 + 276*128 = 35427, B = 20406034, arrivals 88/137. -/
theorem cell6_arrivals :
    iter 88 20406034 = 1 ∧ iter 137 183654305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20406034 ↔ P 183654305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 20406034 ≠ iter k 183654305 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 276: u = 35 + 276*256 = 70691, B = 40718098, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 40718098 = 1 ∧ iter 119 366462881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40718098 ↔ P 366462881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 4076408. -/
theorem cell7_meet : iter 16 40718098 = iter 16 366462881 := by
  decide +kernel
/-- Cell 8 at j = 276: u = 419 + 276*512 = 141731, B = 81637138, arrivals 231/166. -/
theorem cell8_arrivals :
    iter 231 81637138 = 1 ∧ iter 166 734734241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81637138 ↔ P 734734241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 81637138 ≠ iter k 734734241 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 276: u = 675 + 276*1024 = 283299, B = 163180306, arrivals 94/94. -/
theorem cell9_arrivals :
    iter 94 163180306 = 1 ∧ iter 94 1468622753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163180306 ↔ P 1468622753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 36, value 919964. -/
theorem cell9_meet : iter 36 163180306 = iter 36 1468622753 := by
  decide +kernel
/-- Cell 10 at j = 276: u = 163 + 276*2048 = 565411, B = 325676818, arrivals 168/130. -/
theorem cell10_arrivals :
    iter 168 325676818 = 1 ∧ iter 130 2931091361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325676818 ↔ P 2931091361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 167, value 2. -/
theorem cell10_meet : iter 167 325676818 = iter 167 2931091361 := by
  decide +kernel
/-- Cell 11 at j = 276: u = 1187 + 276*4096 = 1131683, B = 651849490, arrivals 96/112. -/
theorem cell11_arrivals :
    iter 96 651849490 = 1 ∧ iter 112 5866645409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 651849490 ↔ P 5866645409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 111, value 2. -/
theorem cell11_meet : iter 111 651849490 = iter 111 5866645409 := by
  decide +kernel
/-- Cell 12 at j = 276: u = 7331 + 276*8192 = 2268323, B = 1306554130, arrivals 132/170. -/
theorem cell12_arrivals :
    iter 132 1306554130 = 1 ∧ iter 170 11758987169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1306554130 ↔ P 11758987169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 169, value 2. -/
theorem cell12_meet : iter 169 1306554130 = iter 169 11758987169 := by
  decide +kernel
/-- Cell 13 at j = 276: u = 3235 + 276*16384 = 4525219, B = 2606526226, arrivals 171/171. -/
theorem cell13_arrivals :
    iter 171 2606526226 = 1 ∧ iter 171 23458736033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2606526226 ↔ P 23458736033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 56, value 22342988. -/
theorem cell13_meet : iter 56 2606526226 = iter 56 23458736033 := by
  decide +kernel
/-- Cell 14 at j = 276: u = 11427 + 276*32768 = 9055395, B = 5215907602, arrivals 99/153. -/
theorem cell14_arrivals :
    iter 99 5215907602 = 1 ∧ iter 153 46943168417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5215907602 ↔ P 46943168417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 152, value 2. -/
theorem cell14_meet : iter 152 5215907602 = iter 152 46943168417 := by
  decide +kernel
/-- Cell 16 at j = 276: u = 27811 + 276*131072 = 36203683, B = 20853321490, arrivals 120/120. -/
theorem cell16_arrivals :
    iter 120 20853321490 = 1 ∧ iter 120 187679893409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20853321490 ↔ P 187679893409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 108, value 416. -/
theorem cell16_meet : iter 108 20853321490 = iter 108 187679893409 := by
  decide +kernel
/-- Cell 17 at j = 276: u = 224419 + 276*262144 = 72576163, B = 41803869970, arrivals 175/175. -/
theorem cell17_arrivals :
    iter 175 41803869970 = 1 ∧ iter 175 376234829729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41803869970 ↔ P 376234829729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 169, value 20. -/
theorem cell17_meet : iter 169 41803869970 = iter 169 376234829729 := by
  decide +kernel
/-- Cell 18 at j = 276: u = 93347 + 276*524288 = 144796835, B = 83402977042, arrivals 157/176. -/
theorem cell18_arrivals :
    iter 157 83402977042 = 1 ∧ iter 176 750626793377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83402977042 ↔ P 750626793377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 83402977042 ≠ iter k 750626793377 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 276: u = 409824419 + 276*452984832 = 125433638051, B = 72249775517458, arrivals 265/246. -/
theorem cell28_arrivals :
    iter 265 72249775517458 = 1 ∧ iter 246 650247979657121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72249775517458 ↔ P 650247979657121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 72249775517458 ≠ iter k 650247979657121 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 276: [1, 3, 4, 6, 8, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 636562 ≠ iter k 5729057 ∧
    iter k 2550034 ≠ iter k 22950305 ∧
    iter k 5098258 ≠ iter k 45884321 ∧
    iter k 20406034 ≠ iter k 183654305 ∧
    iter k 81637138 ≠ iter k 734734241 ∧
    iter k 83402977042 ≠ iter k 750626793377 ∧
    iter k 72249775517458 ≠ iter k 650247979657121 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ276

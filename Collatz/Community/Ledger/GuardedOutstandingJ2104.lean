set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2104.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2104, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2104 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2104.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2104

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










/-- Cell 0 at j = 2104: u = 0 + 2104*2 = 4208, B = 2423890, arrivals 115/80. -/
theorem cell0_arrivals :
    iter 115 2423890 = 1 ∧ iter 80 21815009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2423890 ↔ P 21815009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2423890 ≠ iter k 21815009 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2104: u = 1 + 2104*4 = 8417, B = 4848274, arrivals 108/108. -/
theorem cell1_arrivals :
    iter 108 4848274 = 1 ∧ iter 108 43634465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4848274 ↔ P 43634465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 31487879. -/
theorem cell1_meet : iter 29 4848274 = iter 29 43634465 := by
  decide +kernel
/-- Cell 2 at j = 2104: u = 7 + 2104*8 = 16839, B = 9699346, arrivals 109/155. -/
theorem cell2_arrivals :
    iter 109 9699346 = 1 ∧ iter 155 87294113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9699346 ↔ P 87294113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 154, value 2. -/
theorem cell2_meet : iter 154 9699346 = iter 154 87294113 := by
  decide +kernel
/-- Cell 3 at j = 2104: u = 11 + 2104*16 = 33675, B = 19396882, arrivals 80/164. -/
theorem cell3_arrivals :
    iter 80 19396882 = 1 ∧ iter 164 174571937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19396882 ↔ P 174571937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 163, value 2. -/
theorem cell3_meet : iter 163 19396882 = iter 163 174571937 := by
  decide +kernel
/-- Cell 4 at j = 2104: u = 19 + 2104*32 = 67347, B = 38791954, arrivals 111/111. -/
theorem cell4_arrivals :
    iter 111 38791954 = 1 ∧ iter 111 349127585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38791954 ↔ P 349127585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 42, value 830369. -/
theorem cell4_meet : iter 42 38791954 = iter 42 349127585 := by
  decide +kernel
/-- Cell 5 at j = 2104: u = 3 + 2104*64 = 134659, B = 77563666, arrivals 112/131. -/
theorem cell5_arrivals :
    iter 112 77563666 = 1 ∧ iter 131 698072993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77563666 ↔ P 698072993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 77563666 ≠ iter k 698072993 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2104: u = 99 + 2104*128 = 269411, B = 155180818, arrivals 151/159. -/
theorem cell6_arrivals :
    iter 151 155180818 = 1 ∧ iter 159 1396627361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155180818 ↔ P 1396627361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 158, value 2. -/
theorem cell6_meet : iter 158 155180818 = iter 158 1396627361 := by
  decide +kernel
/-- Cell 7 at j = 2104: u = 35 + 2104*256 = 538659, B = 310267666, arrivals 87/87. -/
theorem cell7_arrivals :
    iter 87 310267666 = 1 ∧ iter 87 2792408993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310267666 ↔ P 2792408993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 31061801. -/
theorem cell7_meet : iter 16 310267666 = iter 16 2792408993 := by
  decide +kernel
/-- Cell 8 at j = 2104: u = 419 + 2104*512 = 1077667, B = 620736274, arrivals 88/88. -/
theorem cell8_arrivals :
    iter 88 620736274 = 1 ∧ iter 88 5586626465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 620736274 ↔ P 5586626465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 46607789. -/
theorem cell8_meet : iter 18 620736274 = iter 18 5586626465 := by
  decide +kernel
/-- Cell 9 at j = 2104: u = 675 + 2104*1024 = 2155171, B = 1241378578, arrivals 124/200. -/
theorem cell9_arrivals :
    iter 124 1241378578 = 1 ∧ iter 200 11172407201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1241378578 ↔ P 11172407201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 199, value 2. -/
theorem cell9_meet : iter 199 1241378578 = iter 199 11172407201 := by
  decide +kernel
/-- Cell 10 at j = 2104: u = 163 + 2104*2048 = 4309155, B = 2482073362, arrivals 87/144. -/
theorem cell10_arrivals :
    iter 87 2482073362 = 1 ∧ iter 144 22338660257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2482073362 ↔ P 22338660257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2482073362 ≠ iter k 22338660257 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2104: u = 1187 + 2104*4096 = 8619171, B = 4964642578, arrivals 145/126. -/
theorem cell11_arrivals :
    iter 145 4964642578 = 1 ∧ iter 126 44681783201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4964642578 ↔ P 44681783201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4964642578 ≠ iter k 44681783201 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2104: u = 7331 + 2104*8192 = 17243299, B = 9932140306, arrivals 92/141. -/
theorem cell12_arrivals :
    iter 92 9932140306 = 1 ∧ iter 141 89389262753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9932140306 ↔ P 89389262753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9932140306 ≠ iter k 89389262753 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2104: u = 3235 + 2104*16384 = 34475171, B = 19857698578, arrivals 128/120. -/
theorem cell13_arrivals :
    iter 128 19857698578 = 1 ∧ iter 120 178719287201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19857698578 ↔ P 178719287201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 127, value 2. -/
theorem cell13_meet : iter 127 19857698578 = iter 127 178719287201 := by
  decide +kernel
/-- Cell 14 at j = 2104: u = 11427 + 2104*32768 = 68955299, B = 39718252306, arrivals 91/159. -/
theorem cell14_arrivals :
    iter 91 39718252306 = 1 ∧ iter 159 357464270753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39718252306 ↔ P 357464270753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 158, value 2. -/
theorem cell14_meet : iter 158 39718252306 = iter 158 357464270753 := by
  decide +kernel
/-- Cell 16 at j = 2104: u = 27811 + 2104*131072 = 275803299, B = 158862700306, arrivals 145/145. -/
theorem cell16_arrivals :
    iter 145 158862700306 = 1 ∧ iter 145 1429764302753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158862700306 ↔ P 1429764302753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 503787296. -/
theorem cell16_meet : iter 40 158862700306 = iter 40 1429764302753 := by
  decide +kernel
/-- Cell 17 at j = 2104: u = 224419 + 2104*262144 = 551775395, B = 317822627602, arrivals 216/146. -/
theorem cell17_arrivals :
    iter 216 317822627602 = 1 ∧ iter 146 2860403648417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317822627602 ↔ P 2860403648417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 215, value 2. -/
theorem cell17_meet : iter 215 317822627602 = iter 215 2860403648417 := by
  decide +kernel
/-- Cell 18 at j = 2104: u = 93347 + 2104*524288 = 1103195299, B = 635440492306, arrivals 147/209. -/
theorem cell18_arrivals :
    iter 147 635440492306 = 1 ∧ iter 209 5718964430753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 635440492306 ↔ P 5718964430753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 208, value 2. -/
theorem cell18_meet : iter 208 635440492306 = iter 208 5718964430753 := by
  decide +kernel
/-- Cell 28 at j = 2104: u = 409824419 + 2104*452984832 = 953489910947, B = 549210188705554, arrivals 252/184. -/
theorem cell28_arrivals :
    iter 252 549210188705554 = 1 ∧ iter 184 4942891698349985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549210188705554 ↔ P 4942891698349985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 251, value 2. -/
theorem cell28_meet : iter 251 549210188705554 = iter 251 4942891698349985 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2104: [0, 5, 10, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2423890 ≠ iter k 21815009 ∧
    iter k 77563666 ≠ iter k 698072993 ∧
    iter k 2482073362 ≠ iter k 22338660257 ∧
    iter k 4964642578 ≠ iter k 44681783201 ∧
    iter k 9932140306 ≠ iter k 89389262753 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2104

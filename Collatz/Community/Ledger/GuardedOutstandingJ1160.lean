set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1160.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1160, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1160 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1160.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1160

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










/-- Cell 0 at j = 1160: u = 0 + 1160*2 = 2320, B = 1336402, arrivals 168/111. -/
theorem cell0_arrivals :
    iter 168 1336402 = 1 ∧ iter 111 12027617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1336402 ↔ P 12027617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1336402 ≠ iter k 12027617 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1160: u = 1 + 1160*4 = 4641, B = 2673298, arrivals 80/196. -/
theorem cell1_arrivals :
    iter 80 2673298 = 1 ∧ iter 196 24059681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2673298 ↔ P 24059681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 195, value 2. -/
theorem cell1_meet : iter 195 2673298 = iter 195 24059681 := by
  decide +kernel
/-- Cell 2 at j = 1160: u = 7 + 1160*8 = 9287, B = 5349394, arrivals 170/97. -/
theorem cell2_arrivals :
    iter 170 5349394 = 1 ∧ iter 97 48144545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5349394 ↔ P 48144545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5349394 ≠ iter k 48144545 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1160: u = 11 + 1160*16 = 18571, B = 10696978, arrivals 114/114. -/
theorem cell3_arrivals :
    iter 114 10696978 = 1 ∧ iter 114 96272801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10696978 ↔ P 96272801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 59, value 3827. -/
theorem cell3_meet : iter 59 10696978 = iter 59 96272801 := by
  decide +kernel
/-- Cell 4 at j = 1160: u = 19 + 1160*32 = 37139, B = 21392146, arrivals 99/99. -/
theorem cell4_arrivals :
    iter 99 21392146 = 1 ∧ iter 99 192529313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21392146 ↔ P 192529313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 33, value 321608. -/
theorem cell4_meet : iter 33 21392146 = iter 33 192529313 := by
  decide +kernel
/-- Cell 5 at j = 1160: u = 3 + 1160*64 = 74243, B = 42764050, arrivals 154/181. -/
theorem cell5_arrivals :
    iter 154 42764050 = 1 ∧ iter 181 384876449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42764050 ↔ P 384876449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 42764050 ≠ iter k 384876449 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1160: u = 99 + 1160*128 = 148579, B = 85581586, arrivals 117/117. -/
theorem cell6_arrivals :
    iter 117 85581586 = 1 ∧ iter 117 770234273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85581586 ↔ P 770234273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 95, value 173. -/
theorem cell6_meet : iter 95 85581586 = iter 95 770234273 := by
  decide +kernel
/-- Cell 7 at j = 1160: u = 35 + 1160*256 = 296995, B = 171069202, arrivals 72/72. -/
theorem cell7_arrivals :
    iter 72 171069202 = 1 ∧ iter 72 1539622817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171069202 ↔ P 1539622817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 17126237. -/
theorem cell7_meet : iter 16 171069202 = iter 16 1539622817 := by
  decide +kernel
/-- Cell 8 at j = 1160: u = 419 + 1160*512 = 594339, B = 342339346, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 342339346 = 1 ∧ iter 157 3081054113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342339346 ↔ P 3081054113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 25704443. -/
theorem cell8_meet : iter 18 342339346 = iter 18 3081054113 := by
  decide +kernel
/-- Cell 9 at j = 1160: u = 675 + 1160*1024 = 1188515, B = 684584722, arrivals 88/88. -/
theorem cell9_arrivals :
    iter 88 684584722 = 1 ∧ iter 88 6161262497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 684584722 ↔ P 6161262497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 14456765. -/
theorem cell9_meet : iter 23 684584722 = iter 23 6161262497 := by
  decide +kernel
/-- Cell 10 at j = 1160: u = 163 + 1160*2048 = 2375843, B = 1368485650, arrivals 75/186. -/
theorem cell10_arrivals :
    iter 75 1368485650 = 1 ∧ iter 186 12316370849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1368485650 ↔ P 12316370849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1368485650 ≠ iter k 12316370849 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1160: u = 1187 + 1160*4096 = 4752547, B = 2737467154, arrivals 125/217. -/
theorem cell11_arrivals :
    iter 125 2737467154 = 1 ∧ iter 217 24637204385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2737467154 ↔ P 24637204385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 216, value 2. -/
theorem cell11_meet : iter 216 2737467154 = iter 216 24637204385 := by
  decide +kernel
/-- Cell 12 at j = 1160: u = 7331 + 1160*8192 = 9510051, B = 5477789458, arrivals 107/115. -/
theorem cell12_arrivals :
    iter 107 5477789458 = 1 ∧ iter 115 49300105121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5477789458 ↔ P 49300105121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 114, value 2. -/
theorem cell12_meet : iter 114 5477789458 = iter 114 49300105121 := by
  decide +kernel
/-- Cell 13 at j = 1160: u = 3235 + 1160*16384 = 19008675, B = 10948996882, arrivals 265/265. -/
theorem cell13_arrivals :
    iter 265 10948996882 = 1 ∧ iter 265 98540971937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10948996882 ↔ P 98540971937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 50, value 24718790. -/
theorem cell13_meet : iter 50 10948996882 = iter 50 98540971937 := by
  decide +kernel
/-- Cell 14 at j = 1160: u = 11427 + 1160*32768 = 38022307, B = 21900848914, arrivals 247/247. -/
theorem cell14_arrivals :
    iter 247 21900848914 = 1 ∧ iter 247 197107640225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21900848914 ↔ P 197107640225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 35, value 740823833. -/
theorem cell14_meet : iter 35 21900848914 = iter 35 197107640225 := by
  decide +kernel
/-- Cell 16 at j = 1160: u = 27811 + 1160*131072 = 152071331, B = 87593086738, arrivals 95/184. -/
theorem cell16_arrivals :
    iter 95 87593086738 = 1 ∧ iter 184 788337780641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87593086738 ↔ P 788337780641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 87593086738 ≠ iter k 788337780641 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1160: u = 224419 + 1160*262144 = 304311459, B = 175283400466, arrivals 120/204. -/
theorem cell17_arrivals :
    iter 120 175283400466 = 1 ∧ iter 204 1577550604193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175283400466 ↔ P 1577550604193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 175283400466 = iter 203 1577550604193 := by
  decide +kernel
/-- Cell 18 at j = 1160: u = 93347 + 1160*524288 = 608267427, B = 350362038034, arrivals 194/194. -/
theorem cell18_arrivals :
    iter 194 350362038034 = 1 ∧ iter 194 3153258342305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350362038034 ↔ P 3153258342305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 95, value 2116469. -/
theorem cell18_meet : iter 95 350362038034 = iter 95 3153258342305 := by
  decide +kernel
/-- Cell 28 at j = 1160: u = 409824419 + 1160*452984832 = 525872229539, B = 302902404214546, arrivals 221/191. -/
theorem cell28_arrivals :
    iter 221 302902404214546 = 1 ∧ iter 191 2726121637930913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302902404214546 ↔ P 2726121637930913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 220, value 2. -/
theorem cell28_meet : iter 220 302902404214546 = iter 220 2726121637930913 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1160: [0, 2, 5, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1336402 ≠ iter k 12027617 ∧
    iter k 5349394 ≠ iter k 48144545 ∧
    iter k 42764050 ≠ iter k 384876449 ∧
    iter k 1368485650 ≠ iter k 12316370849 ∧
    iter k 87593086738 ≠ iter k 788337780641 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1160

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1603.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1603, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1603 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1603.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1603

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










/-- Cell 0 at j = 1603: u = 0 + 1603*2 = 3206, B = 1846738, arrivals 105/59. -/
theorem cell0_arrivals :
    iter 105 1846738 = 1 ∧ iter 59 16620641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1846738 ↔ P 16620641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 104, value 2. -/
theorem cell0_meet : iter 104 1846738 = iter 104 16620641 := by
  decide +kernel
/-- Cell 1 at j = 1603: u = 1 + 1603*4 = 6413, B = 3693970, arrivals 152/152. -/
theorem cell1_arrivals :
    iter 152 3693970 = 1 ∧ iter 152 33245729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3693970 ↔ P 33245729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 39, value 210863. -/
theorem cell1_meet : iter 39 3693970 = iter 39 33245729 := by
  decide +kernel
/-- Cell 2 at j = 1603: u = 7 + 1603*8 = 12831, B = 7390738, arrivals 134/110. -/
theorem cell2_arrivals :
    iter 134 7390738 = 1 ∧ iter 110 66516641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7390738 ↔ P 66516641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 133, value 2. -/
theorem cell2_meet : iter 133 7390738 = iter 133 66516641 := by
  decide +kernel
/-- Cell 3 at j = 1603: u = 11 + 1603*16 = 25659, B = 14779666, arrivals 154/200. -/
theorem cell3_arrivals :
    iter 154 14779666 = 1 ∧ iter 200 133016993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14779666 ↔ P 133016993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 199, value 2. -/
theorem cell3_meet : iter 199 14779666 = iter 199 133016993 := by
  decide +kernel
/-- Cell 4 at j = 1603: u = 19 + 1603*32 = 51315, B = 29557522, arrivals 147/201. -/
theorem cell4_arrivals :
    iter 147 29557522 = 1 ∧ iter 201 266017697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29557522 ↔ P 266017697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 200, value 2. -/
theorem cell4_meet : iter 200 29557522 = iter 200 266017697 := by
  decide +kernel
/-- Cell 5 at j = 1603: u = 3 + 1603*64 = 102595, B = 59094802, arrivals 129/113. -/
theorem cell5_arrivals :
    iter 129 59094802 = 1 ∧ iter 113 531853217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59094802 ↔ P 531853217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 128, value 2. -/
theorem cell5_meet : iter 128 59094802 = iter 128 531853217 := by
  decide +kernel
/-- Cell 6 at j = 1603: u = 99 + 1603*128 = 205283, B = 118243090, arrivals 184/65. -/
theorem cell6_arrivals :
    iter 184 118243090 = 1 ∧ iter 65 1064187809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118243090 ↔ P 1064187809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 118243090 ≠ iter k 1064187809 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1603: u = 35 + 1603*256 = 410403, B = 236392210, arrivals 120/158. -/
theorem cell7_arrivals :
    iter 120 236392210 = 1 ∧ iter 158 2127529889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236392210 ↔ P 2127529889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 157, value 2. -/
theorem cell7_meet : iter 157 236392210 = iter 157 2127529889 := by
  decide +kernel
/-- Cell 8 at j = 1603: u = 419 + 1603*512 = 821155, B = 472985362, arrivals 75/132. -/
theorem cell8_arrivals :
    iter 75 472985362 = 1 ∧ iter 132 4256868257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472985362 ↔ P 4256868257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 472985362 ≠ iter k 4256868257 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1603: u = 675 + 1603*1024 = 1642147, B = 945876754, arrivals 114/117. -/
theorem cell9_arrivals :
    iter 114 945876754 = 1 ∧ iter 117 8512890785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 945876754 ↔ P 8512890785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 945876754 ≠ iter k 8512890785 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1603: u = 163 + 1603*2048 = 3283107, B = 1891069714, arrivals 188/161. -/
theorem cell10_arrivals :
    iter 188 1891069714 = 1 ∧ iter 161 17019627425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1891069714 ↔ P 17019627425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1891069714 ≠ iter k 17019627425 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1603: u = 1187 + 1603*4096 = 6567075, B = 3782635282, arrivals 208/208. -/
theorem cell11_arrivals :
    iter 208 3782635282 = 1 ∧ iter 208 34043717537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3782635282 ↔ P 34043717537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 76, value 1825940. -/
theorem cell11_meet : iter 76 3782635282 = iter 76 34043717537 := by
  decide +kernel
/-- Cell 12 at j = 1603: u = 7331 + 1603*8192 = 13139107, B = 7568125714, arrivals 209/136. -/
theorem cell12_arrivals :
    iter 209 7568125714 = 1 ∧ iter 136 68113131425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7568125714 ↔ P 68113131425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7568125714 ≠ iter k 68113131425 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1603: u = 3235 + 1603*16384 = 26266787, B = 15129669394, arrivals 221/153. -/
theorem cell13_arrivals :
    iter 221 15129669394 = 1 ∧ iter 153 136167024545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15129669394 ↔ P 136167024545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 220, value 2. -/
theorem cell13_meet : iter 220 15129669394 = iter 220 136167024545 := by
  decide +kernel
/-- Cell 14 at j = 1603: u = 11427 + 1603*32768 = 52538531, B = 30262193938, arrivals 154/154. -/
theorem cell14_arrivals :
    iter 154 30262193938 = 1 ∧ iter 154 272359745441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30262193938 ↔ P 272359745441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 80, value 304337. -/
theorem cell14_meet : iter 80 30262193938 = iter 80 272359745441 := by
  decide +kernel
/-- Cell 16 at j = 1603: u = 27811 + 1603*131072 = 210136227, B = 121038466834, arrivals 232/167. -/
theorem cell16_arrivals :
    iter 232 121038466834 = 1 ∧ iter 167 1089346201505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121038466834 ↔ P 1089346201505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 121038466834 ≠ iter k 1089346201505 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1603: u = 224419 + 1603*262144 = 420441251, B = 242174160658, arrivals 125/160. -/
theorem cell17_arrivals :
    iter 125 242174160658 = 1 ∧ iter 160 2179567445921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242174160658 ↔ P 2179567445921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 242174160658 ≠ iter k 2179567445921 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1603: u = 93347 + 1603*524288 = 840527011, B = 484143558418, arrivals 150/196. -/
theorem cell18_arrivals :
    iter 150 484143558418 = 1 ∧ iter 196 4357292025761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484143558418 ↔ P 4357292025761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 195, value 2. -/
theorem cell18_meet : iter 195 484143558418 = iter 195 4357292025761 := by
  decide +kernel
/-- Cell 28 at j = 1603: u = 409824419 + 1603*452984832 = 726544510115, B = 418489637826322, arrivals 182/231. -/
theorem cell28_arrivals :
    iter 182 418489637826322 = 1 ∧ iter 231 3766406740436897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418489637826322 ↔ P 3766406740436897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 418489637826322 ≠ iter k 3766406740436897 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1603: [6, 8, 9, 10, 12, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 118243090 ≠ iter k 1064187809 ∧
    iter k 472985362 ≠ iter k 4256868257 ∧
    iter k 945876754 ≠ iter k 8512890785 ∧
    iter k 1891069714 ≠ iter k 17019627425 ∧
    iter k 7568125714 ≠ iter k 68113131425 ∧
    iter k 121038466834 ≠ iter k 1089346201505 ∧
    iter k 242174160658 ≠ iter k 2179567445921 ∧
    iter k 418489637826322 ≠ iter k 3766406740436897 :=
  ⟨cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1603

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3431.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3431, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3431 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3431.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3431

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










/-- Cell 0 at j = 3431: u = 0 + 3431*2 = 6862, B = 3952594, arrivals 160/160. -/
theorem cell0_arrivals :
    iter 160 3952594 = 1 ∧ iter 160 35573345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3952594 ↔ P 35573345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 55, value 609869. -/
theorem cell0_meet : iter 55 3952594 = iter 55 35573345 := by
  decide +kernel
/-- Cell 1 at j = 3431: u = 1 + 3431*4 = 13725, B = 7905682, arrivals 123/142. -/
theorem cell1_arrivals :
    iter 123 7905682 = 1 ∧ iter 142 71151137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7905682 ↔ P 71151137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7905682 ≠ iter k 71151137 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3431: u = 7 + 3431*8 = 27455, B = 15814162, arrivals 86/86. -/
theorem cell2_arrivals :
    iter 86 15814162 = 1 ∧ iter 86 142327457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15814162 ↔ P 142327457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 76, value 11. -/
theorem cell2_meet : iter 76 15814162 = iter 76 142327457 := by
  decide +kernel
/-- Cell 3 at j = 3431: u = 11 + 3431*16 = 54907, B = 31626514, arrivals 125/133. -/
theorem cell3_arrivals :
    iter 125 31626514 = 1 ∧ iter 133 284638625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31626514 ↔ P 284638625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 132, value 2. -/
theorem cell3_meet : iter 132 31626514 = iter 132 284638625 := by
  decide +kernel
/-- Cell 4 at j = 3431: u = 19 + 3431*32 = 109811, B = 63251218, arrivals 164/102. -/
theorem cell4_arrivals :
    iter 164 63251218 = 1 ∧ iter 102 569260961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63251218 ↔ P 569260961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 163, value 2. -/
theorem cell4_meet : iter 163 63251218 = iter 163 569260961 := by
  decide +kernel
/-- Cell 5 at j = 3431: u = 3 + 3431*64 = 219587, B = 126482194, arrivals 154/154. -/
theorem cell5_arrivals :
    iter 154 126482194 = 1 ∧ iter 154 1138339745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126482194 ↔ P 1138339745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 72, value 8791922. -/
theorem cell5_meet : iter 72 126482194 = iter 72 1138339745 := by
  decide +kernel
/-- Cell 6 at j = 3431: u = 99 + 3431*128 = 439267, B = 253017874, arrivals 155/104. -/
theorem cell6_arrivals :
    iter 155 253017874 = 1 ∧ iter 104 2277160865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253017874 ↔ P 2277160865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 253017874 ≠ iter k 2277160865 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3431: u = 35 + 3431*256 = 878371, B = 505941778, arrivals 137/91. -/
theorem cell7_arrivals :
    iter 137 505941778 = 1 ∧ iter 91 4553476001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505941778 ↔ P 4553476001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 136, value 2. -/
theorem cell7_meet : iter 136 505941778 = iter 136 4553476001 := by
  decide +kernel
/-- Cell 8 at j = 3431: u = 419 + 3431*512 = 1757091, B = 1012084498, arrivals 106/195. -/
theorem cell8_arrivals :
    iter 106 1012084498 = 1 ∧ iter 195 9108760481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1012084498 ↔ P 9108760481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1012084498 ≠ iter k 9108760481 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3431: u = 675 + 3431*1024 = 3514019, B = 2024075026, arrivals 123/123. -/
theorem cell9_arrivals :
    iter 123 2024075026 = 1 ∧ iter 123 18216675233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2024075026 ↔ P 18216675233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 94, value 911. -/
theorem cell9_meet : iter 94 2024075026 = iter 94 18216675233 := by
  decide +kernel
/-- Cell 10 at j = 3431: u = 163 + 3431*2048 = 7026851, B = 4047466258, arrivals 140/159. -/
theorem cell10_arrivals :
    iter 140 4047466258 = 1 ∧ iter 159 36427196321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4047466258 ↔ P 36427196321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4047466258 ≠ iter k 36427196321 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3431: u = 1187 + 3431*4096 = 14054563, B = 8095428370, arrivals 141/198. -/
theorem cell11_arrivals :
    iter 141 8095428370 = 1 ∧ iter 198 72858855329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8095428370 ↔ P 72858855329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8095428370 ≠ iter k 72858855329 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3431: u = 7331 + 3431*8192 = 28114083, B = 16193711890, arrivals 96/126. -/
theorem cell12_arrivals :
    iter 96 16193711890 = 1 ∧ iter 126 145743407009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16193711890 ↔ P 145743407009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 125, value 2. -/
theorem cell12_meet : iter 125 16193711890 = iter 125 145743407009 := by
  decide +kernel
/-- Cell 13 at j = 3431: u = 3235 + 3431*16384 = 56216739, B = 32380841746, arrivals 143/246. -/
theorem cell13_arrivals :
    iter 143 32380841746 = 1 ∧ iter 246 291427575713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32380841746 ↔ P 291427575713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32380841746 ≠ iter k 291427575713 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3431: u = 11427 + 3431*32768 = 112438435, B = 64764538642, arrivals 182/128. -/
theorem cell14_arrivals :
    iter 182 64764538642 = 1 ∧ iter 128 582880847777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64764538642 ↔ P 582880847777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 181, value 2. -/
theorem cell14_meet : iter 181 64764538642 = iter 181 582880847777 := by
  decide +kernel
/-- Cell 16 at j = 3431: u = 27811 + 3431*131072 = 449735843, B = 259047845650, arrivals 146/146. -/
theorem cell16_arrivals :
    iter 146 259047845650 = 1 ∧ iter 146 2331430610849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259047845650 ↔ P 2331430610849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 81135371. -/
theorem cell16_meet : iter 37 259047845650 = iter 37 2331430610849 := by
  decide +kernel
/-- Cell 17 at j = 3431: u = 224419 + 3431*262144 = 899640483, B = 518192918290, arrivals 212/212. -/
theorem cell17_arrivals :
    iter 212 518192918290 = 1 ∧ iter 212 4663736264609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518192918290 ↔ P 4663736264609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 73, value 305003. -/
theorem cell17_meet : iter 73 518192918290 = iter 73 4663736264609 := by
  decide +kernel
/-- Cell 18 at j = 3431: u = 93347 + 3431*524288 = 1798925475, B = 1036181073682, arrivals 251/148. -/
theorem cell18_arrivals :
    iter 251 1036181073682 = 1 ∧ iter 148 9325629663137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1036181073682 ↔ P 9325629663137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1036181073682 ≠ iter k 9325629663137 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3431: u = 409824419 + 3431*452984832 = 1554600783011, B = 895450051014418, arrivals 229/210. -/
theorem cell28_arrivals :
    iter 229 895450051014418 = 1 ∧ iter 210 8059050459129761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 895450051014418 ↔ P 8059050459129761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 895450051014418 ≠ iter k 8059050459129761 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3431: [1, 6, 8, 10, 11, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7905682 ≠ iter k 71151137 ∧
    iter k 253017874 ≠ iter k 2277160865 ∧
    iter k 1012084498 ≠ iter k 9108760481 ∧
    iter k 4047466258 ≠ iter k 36427196321 ∧
    iter k 8095428370 ≠ iter k 72858855329 ∧
    iter k 32380841746 ≠ iter k 291427575713 ∧
    iter k 1036181073682 ≠ iter k 9325629663137 ∧
    iter k 895450051014418 ≠ iter k 8059050459129761 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3431

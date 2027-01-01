set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2634.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2634, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2634 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2634.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2634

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










/-- Cell 0 at j = 2634: u = 0 + 2634*2 = 5268, B = 3034450, arrivals 101/101. -/
theorem cell0_arrivals :
    iter 101 3034450 = 1 ∧ iter 101 27310049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3034450 ↔ P 27310049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 65, value 37037. -/
theorem cell0_meet : iter 65 3034450 = iter 65 27310049 := by
  decide +kernel
/-- Cell 1 at j = 2634: u = 1 + 2634*4 = 10537, B = 6069394, arrivals 159/59. -/
theorem cell1_arrivals :
    iter 159 6069394 = 1 ∧ iter 59 54624545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6069394 ↔ P 54624545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 158, value 2. -/
theorem cell1_meet : iter 158 6069394 = iter 158 54624545 := by
  decide +kernel
/-- Cell 2 at j = 2634: u = 7 + 2634*8 = 21079, B = 12141586, arrivals 92/149. -/
theorem cell2_arrivals :
    iter 92 12141586 = 1 ∧ iter 149 109274273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12141586 ↔ P 109274273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12141586 ≠ iter k 109274273 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2634: u = 11 + 2634*16 = 42155, B = 24281362, arrivals 77/150. -/
theorem cell3_arrivals :
    iter 77 24281362 = 1 ∧ iter 150 218532257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24281362 ↔ P 218532257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24281362 ≠ iter k 218532257 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2634: u = 19 + 2634*32 = 84307, B = 48560914, arrivals 67/132. -/
theorem cell4_arrivals :
    iter 67 48560914 = 1 ∧ iter 132 437048225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48560914 ↔ P 437048225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 48560914 ≠ iter k 437048225 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2634: u = 3 + 2634*64 = 168579, B = 97101586, arrivals 106/236. -/
theorem cell5_arrivals :
    iter 106 97101586 = 1 ∧ iter 236 873914273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97101586 ↔ P 873914273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 235, value 2. -/
theorem cell5_meet : iter 235 97101586 = iter 235 873914273 := by
  decide +kernel
/-- Cell 6 at j = 2634: u = 99 + 2634*128 = 337251, B = 194256658, arrivals 153/153. -/
theorem cell6_arrivals :
    iter 153 194256658 = 1 ∧ iter 153 1748309921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194256658 ↔ P 1748309921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 18460028. -/
theorem cell6_meet : iter 24 194256658 = iter 24 1748309921 := by
  decide +kernel
/-- Cell 7 at j = 2634: u = 35 + 2634*256 = 674339, B = 388419346, arrivals 108/173. -/
theorem cell7_arrivals :
    iter 108 388419346 = 1 ∧ iter 173 3495774113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388419346 ↔ P 3495774113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 388419346 ≠ iter k 3495774113 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2634: u = 419 + 2634*512 = 1349027, B = 777039634, arrivals 147/82. -/
theorem cell8_arrivals :
    iter 147 777039634 = 1 ∧ iter 82 6993356705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 777039634 ↔ P 6993356705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 777039634 ≠ iter k 6993356705 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2634: u = 675 + 2634*1024 = 2697891, B = 1553985298, arrivals 99/148. -/
theorem cell9_arrivals :
    iter 99 1553985298 = 1 ∧ iter 148 13985867681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1553985298 ↔ P 13985867681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1553985298 ≠ iter k 13985867681 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2634: u = 163 + 2634*2048 = 5394595, B = 3107286802, arrivals 111/241. -/
theorem cell10_arrivals :
    iter 111 3107286802 = 1 ∧ iter 241 27965581217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3107286802 ↔ P 27965581217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 240, value 2. -/
theorem cell10_meet : iter 240 3107286802 = iter 240 27965581217 := by
  decide +kernel
/-- Cell 11 at j = 2634: u = 1187 + 2634*4096 = 10790051, B = 6215069458, arrivals 177/177. -/
theorem cell11_arrivals :
    iter 177 6215069458 = 1 ∧ iter 177 55935625121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6215069458 ↔ P 55935625121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 70077521. -/
theorem cell11_meet : iter 35 6215069458 = iter 35 55935625121 := by
  decide +kernel
/-- Cell 12 at j = 2634: u = 7331 + 2634*8192 = 21585059, B = 12432994066, arrivals 170/159. -/
theorem cell12_arrivals :
    iter 170 12432994066 = 1 ∧ iter 159 111896946593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12432994066 ↔ P 111896946593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12432994066 ≠ iter k 111896946593 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2634: u = 3235 + 2634*16384 = 43158691, B = 24859406098, arrivals 103/155. -/
theorem cell13_arrivals :
    iter 103 24859406098 = 1 ∧ iter 155 223734654881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24859406098 ↔ P 223734654881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 154, value 2. -/
theorem cell13_meet : iter 154 24859406098 = iter 154 223734654881 := by
  decide +kernel
/-- Cell 14 at j = 2634: u = 11427 + 2634*32768 = 86322339, B = 49721667346, arrivals 156/156. -/
theorem cell14_arrivals :
    iter 156 49721667346 = 1 ∧ iter 156 447495006113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49721667346 ↔ P 447495006113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 64, value 44951960. -/
theorem cell14_meet : iter 64 49721667346 = iter 64 447495006113 := by
  decide +kernel
/-- Cell 16 at j = 2634: u = 27811 + 2634*131072 = 345271459, B = 198876360466, arrivals 117/174. -/
theorem cell16_arrivals :
    iter 117 198876360466 = 1 ∧ iter 174 1789887244193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198876360466 ↔ P 1789887244193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 198876360466 ≠ iter k 1789887244193 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2634: u = 224419 + 2634*262144 = 690711715, B = 397849947922, arrivals 145/221. -/
theorem cell17_arrivals :
    iter 145 397849947922 = 1 ∧ iter 221 3580649531297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397849947922 ↔ P 3580649531297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 220, value 2. -/
theorem cell17_meet : iter 220 397849947922 = iter 220 3580649531297 := by
  decide +kernel
/-- Cell 18 at j = 2634: u = 93347 + 2634*524288 = 1381067939, B = 795495132946, arrivals 165/165. -/
theorem cell18_arrivals :
    iter 165 795495132946 = 1 ∧ iter 165 7159456196513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 795495132946 ↔ P 7159456196513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 47, value 177376196. -/
theorem cell18_meet : iter 47 795495132946 = iter 47 7159456196513 := by
  decide +kernel
/-- Cell 28 at j = 2634: u = 409824419 + 2634*452984832 = 1193571871907, B = 687497398218514, arrivals 165/249. -/
theorem cell28_arrivals :
    iter 165 687497398218514 = 1 ∧ iter 249 6187476583966625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 687497398218514 ↔ P 6187476583966625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 248, value 2. -/
theorem cell28_meet : iter 248 687497398218514 = iter 248 6187476583966625 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2634: [2, 3, 4, 7, 8, 9, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12141586 ≠ iter k 109274273 ∧
    iter k 24281362 ≠ iter k 218532257 ∧
    iter k 48560914 ≠ iter k 437048225 ∧
    iter k 388419346 ≠ iter k 3495774113 ∧
    iter k 777039634 ≠ iter k 6993356705 ∧
    iter k 1553985298 ≠ iter k 13985867681 ∧
    iter k 12432994066 ≠ iter k 111896946593 ∧
    iter k 198876360466 ≠ iter k 1789887244193 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2634

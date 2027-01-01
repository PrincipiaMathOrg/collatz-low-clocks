set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3921.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3921, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3921 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3921.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3921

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










/-- Cell 0 at j = 3921: u = 0 + 3921*2 = 7842, B = 4517074, arrivals 127/173. -/
theorem cell0_arrivals :
    iter 127 4517074 = 1 ∧ iter 173 40653665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4517074 ↔ P 40653665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 172, value 2. -/
theorem cell0_meet : iter 172 4517074 = iter 172 40653665 := by
  decide +kernel
/-- Cell 1 at j = 3921: u = 1 + 3921*4 = 15685, B = 9034642, arrivals 128/101. -/
theorem cell1_arrivals :
    iter 128 9034642 = 1 ∧ iter 101 81311777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9034642 ↔ P 81311777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9034642 ≠ iter k 81311777 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3921: u = 7 + 3921*8 = 31375, B = 18072082, arrivals 148/110. -/
theorem cell2_arrivals :
    iter 148 18072082 = 1 ∧ iter 110 162648737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18072082 ↔ P 162648737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 147, value 2. -/
theorem cell2_meet : iter 147 18072082 = iter 147 162648737 := by
  decide +kernel
/-- Cell 3 at j = 3921: u = 11 + 3921*16 = 62747, B = 36142354, arrivals 130/111. -/
theorem cell3_arrivals :
    iter 130 36142354 = 1 ∧ iter 111 325281185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36142354 ↔ P 325281185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36142354 ≠ iter k 325281185 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3921: u = 19 + 3921*32 = 125491, B = 72282898, arrivals 104/112. -/
theorem cell4_arrivals :
    iter 104 72282898 = 1 ∧ iter 112 650546081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72282898 ↔ P 650546081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 111, value 2. -/
theorem cell4_meet : iter 111 72282898 = iter 111 650546081 := by
  decide +kernel
/-- Cell 5 at j = 3921: u = 3 + 3921*64 = 250947, B = 144545554, arrivals 162/86. -/
theorem cell5_arrivals :
    iter 162 144545554 = 1 ∧ iter 86 1300909985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144545554 ↔ P 1300909985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 161, value 2. -/
theorem cell5_meet : iter 161 144545554 = iter 161 1300909985 := by
  decide +kernel
/-- Cell 6 at j = 3921: u = 99 + 3921*128 = 501987, B = 289144594, arrivals 114/114. -/
theorem cell6_arrivals :
    iter 114 289144594 = 1 ∧ iter 114 2602301345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289144594 ↔ P 2602301345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 36636185. -/
theorem cell6_meet : iter 22 289144594 = iter 22 2602301345 := by
  decide +kernel
/-- Cell 7 at j = 3921: u = 35 + 3921*256 = 1003811, B = 578195218, arrivals 180/180. -/
theorem cell7_arrivals :
    iter 180 578195218 = 1 ∧ iter 180 5203756961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578195218 ↔ P 5203756961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 86827214. -/
theorem cell7_meet : iter 17 578195218 = iter 17 5203756961 := by
  decide +kernel
/-- Cell 8 at j = 3921: u = 419 + 3921*512 = 2007971, B = 1156591378, arrivals 238/238. -/
theorem cell8_arrivals :
    iter 238 1156591378 = 1 ∧ iter 238 10409322401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1156591378 ↔ P 10409322401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 42, value 8252543. -/
theorem cell8_meet : iter 42 1156591378 = iter 42 10409322401 := by
  decide +kernel
/-- Cell 9 at j = 3921: u = 675 + 3921*1024 = 4015779, B = 2313088786, arrivals 155/109. -/
theorem cell9_arrivals :
    iter 155 2313088786 = 1 ∧ iter 109 20817799073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2313088786 ↔ P 20817799073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 154, value 2. -/
theorem cell9_meet : iter 154 2313088786 = iter 154 20817799073 := by
  decide +kernel
/-- Cell 10 at j = 3921: u = 163 + 3921*2048 = 8030371, B = 4625493778, arrivals 175/137. -/
theorem cell10_arrivals :
    iter 175 4625493778 = 1 ∧ iter 137 41629444001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4625493778 ↔ P 41629444001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 4625493778 = iter 174 41629444001 := by
  decide +kernel
/-- Cell 11 at j = 3921: u = 1187 + 3921*4096 = 16061603, B = 9251483410, arrivals 168/184. -/
theorem cell11_arrivals :
    iter 168 9251483410 = 1 ∧ iter 184 83263350689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9251483410 ↔ P 83263350689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 183, value 2. -/
theorem cell11_meet : iter 183 9251483410 = iter 183 83263350689 := by
  decide +kernel
/-- Cell 12 at j = 3921: u = 7331 + 3921*8192 = 32128163, B = 18505821970, arrivals 120/196. -/
theorem cell12_arrivals :
    iter 120 18505821970 = 1 ∧ iter 196 166552397729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18505821970 ↔ P 166552397729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 195, value 2. -/
theorem cell12_meet : iter 195 18505821970 = iter 195 166552397729 := by
  decide +kernel
/-- Cell 13 at j = 3921: u = 3235 + 3921*16384 = 64244899, B = 37005061906, arrivals 140/186. -/
theorem cell13_arrivals :
    iter 140 37005061906 = 1 ∧ iter 186 333045557153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37005061906 ↔ P 333045557153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 185, value 2. -/
theorem cell13_meet : iter 185 37005061906 = iter 185 333045557153 := by
  decide +kernel
/-- Cell 14 at j = 3921: u = 11427 + 3921*32768 = 128494755, B = 74012978962, arrivals 122/209. -/
theorem cell14_arrivals :
    iter 122 74012978962 = 1 ∧ iter 209 666116810657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74012978962 ↔ P 666116810657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 74012978962 ≠ iter k 666116810657 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3921: u = 27811 + 3921*131072 = 513961123, B = 296041606930, arrivals 162/189. -/
theorem cell16_arrivals :
    iter 162 296041606930 = 1 ∧ iter 189 2664374462369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296041606930 ↔ P 2664374462369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 296041606930 ≠ iter k 2664374462369 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3921: u = 224419 + 3921*262144 = 1028091043, B = 592180440850, arrivals 117/125. -/
theorem cell17_arrivals :
    iter 117 592180440850 = 1 ∧ iter 125 5329623967649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592180440850 ↔ P 5329623967649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 124, value 2. -/
theorem cell17_meet : iter 124 592180440850 = iter 124 5329623967649 := by
  decide +kernel
/-- Cell 18 at j = 3921: u = 93347 + 3921*524288 = 2055826595, B = 1184156118802, arrivals 175/175. -/
theorem cell18_arrivals :
    iter 175 1184156118802 = 1 ∧ iter 175 10657405069217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1184156118802 ↔ P 10657405069217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 78, value 15878090. -/
theorem cell18_meet : iter 78 1184156118802 = iter 78 10657405069217 := by
  decide +kernel
/-- Cell 28 at j = 3921: u = 409824419 + 3921*452984832 = 1776563350691, B = 1023300489998098, arrivals 253/169. -/
theorem cell28_arrivals :
    iter 253 1023300489998098 = 1 ∧ iter 169 9209704409982881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1023300489998098 ↔ P 9209704409982881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 252, value 2. -/
theorem cell28_meet : iter 252 1023300489998098 = iter 252 9209704409982881 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3921: [1, 3, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9034642 ≠ iter k 81311777 ∧
    iter k 36142354 ≠ iter k 325281185 ∧
    iter k 74012978962 ≠ iter k 666116810657 ∧
    iter k 296041606930 ≠ iter k 2664374462369 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3921

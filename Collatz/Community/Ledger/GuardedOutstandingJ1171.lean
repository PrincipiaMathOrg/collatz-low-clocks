set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1171.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1171, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1171 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1171.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1171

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










/-- Cell 0 at j = 1171: u = 0 + 1171*2 = 2342, B = 1349074, arrivals 149/92. -/
theorem cell0_arrivals :
    iter 149 1349074 = 1 ∧ iter 92 12141665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1349074 ↔ P 12141665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1349074 ≠ iter k 12141665 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1171: u = 1 + 1171*4 = 4685, B = 2698642, arrivals 112/112. -/
theorem cell1_arrivals :
    iter 112 2698642 = 1 ∧ iter 112 24287777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2698642 ↔ P 24287777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 30, value 36065. -/
theorem cell1_meet : iter 30 2698642 = iter 30 24287777 := by
  decide +kernel
/-- Cell 2 at j = 1171: u = 7 + 1171*8 = 9375, B = 5400082, arrivals 124/94. -/
theorem cell2_arrivals :
    iter 124 5400082 = 1 ∧ iter 94 48600737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5400082 ↔ P 48600737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 5400082 = iter 123 48600737 := by
  decide +kernel
/-- Cell 3 at j = 1171: u = 11 + 1171*16 = 18747, B = 10798354, arrivals 63/152. -/
theorem cell3_arrivals :
    iter 63 10798354 = 1 ∧ iter 152 97185185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10798354 ↔ P 97185185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10798354 ≠ iter k 97185185 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1171: u = 19 + 1171*32 = 37491, B = 21594898, arrivals 64/145. -/
theorem cell4_arrivals :
    iter 64 21594898 = 1 ∧ iter 145 194354081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21594898 ↔ P 194354081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 21594898 ≠ iter k 194354081 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1171: u = 3 + 1171*64 = 74947, B = 43169554, arrivals 135/97. -/
theorem cell5_arrivals :
    iter 135 43169554 = 1 ∧ iter 97 388525985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43169554 ↔ P 388525985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 134, value 2. -/
theorem cell5_meet : iter 134 43169554 = iter 134 388525985 := by
  decide +kernel
/-- Cell 6 at j = 1171: u = 99 + 1171*128 = 149987, B = 86392594, arrivals 109/109. -/
theorem cell6_arrivals :
    iter 109 86392594 = 1 ∧ iter 109 777533345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86392594 ↔ P 777533345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 1461170. -/
theorem cell6_meet : iter 36 86392594 = iter 36 777533345 := by
  decide +kernel
/-- Cell 7 at j = 1171: u = 35 + 1171*256 = 299811, B = 172691218, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 172691218 = 1 ∧ iter 167 1554220961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172691218 ↔ P 1554220961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 58349099. -/
theorem cell7_meet : iter 19 172691218 = iter 19 1554220961 := by
  decide +kernel
/-- Cell 8 at j = 1171: u = 419 + 1171*512 = 599971, B = 345583378, arrivals 176/138. -/
theorem cell8_arrivals :
    iter 176 345583378 = 1 ∧ iter 138 3110250401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345583378 ↔ P 3110250401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 175, value 2. -/
theorem cell8_meet : iter 175 345583378 = iter 175 3110250401 := by
  decide +kernel
/-- Cell 9 at j = 1171: u = 675 + 1171*1024 = 1199779, B = 691072786, arrivals 101/101. -/
theorem cell9_arrivals :
    iter 101 691072786 = 1 ∧ iter 101 6219655073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 691072786 ↔ P 6219655073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 64, value 7715. -/
theorem cell9_meet : iter 64 691072786 = iter 64 6219655073 := by
  decide +kernel
/-- Cell 10 at j = 1171: u = 163 + 1171*2048 = 2398371, B = 1381461778, arrivals 170/170. -/
theorem cell10_arrivals :
    iter 170 1381461778 = 1 ∧ iter 170 12433156001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1381461778 ↔ P 12433156001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 141, value 911. -/
theorem cell10_meet : iter 141 1381461778 = iter 141 12433156001 := by
  decide +kernel
/-- Cell 11 at j = 1171: u = 1187 + 1171*4096 = 4797603, B = 2763419410, arrivals 103/141. -/
theorem cell11_arrivals :
    iter 103 2763419410 = 1 ∧ iter 141 24870774689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2763419410 ↔ P 24870774689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 140, value 2. -/
theorem cell11_meet : iter 140 2763419410 = iter 140 24870774689 := by
  decide +kernel
/-- Cell 12 at j = 1171: u = 7331 + 1171*8192 = 9600163, B = 5529693970, arrivals 180/172. -/
theorem cell12_arrivals :
    iter 180 5529693970 = 1 ∧ iter 172 49767245729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5529693970 ↔ P 49767245729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 179, value 2. -/
theorem cell12_meet : iter 179 5529693970 = iter 179 49767245729 := by
  decide +kernel
/-- Cell 13 at j = 1171: u = 3235 + 1171*16384 = 19188899, B = 11052805906, arrivals 105/200. -/
theorem cell13_arrivals :
    iter 105 11052805906 = 1 ∧ iter 200 99475253153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11052805906 ↔ P 99475253153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11052805906 ≠ iter k 99475253153 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1171: u = 11427 + 1171*32768 = 38382755, B = 22108466962, arrivals 117/174. -/
theorem cell14_arrivals :
    iter 117 22108466962 = 1 ∧ iter 174 198976202657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22108466962 ↔ P 198976202657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 22108466962 ≠ iter k 198976202657 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1171: u = 27811 + 1171*131072 = 153513123, B = 88423558930, arrivals 211/176. -/
theorem cell16_arrivals :
    iter 211 88423558930 = 1 ∧ iter 176 795812030369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88423558930 ↔ P 795812030369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 88423558930 ≠ iter k 795812030369 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1171: u = 224419 + 1171*262144 = 307195043, B = 176944344850, arrivals 101/147. -/
theorem cell17_arrivals :
    iter 101 176944344850 = 1 ∧ iter 147 1592499103649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176944344850 ↔ P 1592499103649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 146, value 2. -/
theorem cell17_meet : iter 146 176944344850 = iter 146 1592499103649 := by
  decide +kernel
/-- Cell 18 at j = 1171: u = 93347 + 1171*524288 = 614034595, B = 353683926802, arrivals 140/224. -/
theorem cell18_arrivals :
    iter 140 353683926802 = 1 ∧ iter 224 3183155341217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353683926802 ↔ P 3183155341217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 223, value 2. -/
theorem cell18_meet : iter 223 353683926802 = iter 223 3183155341217 := by
  decide +kernel
/-- Cell 28 at j = 1171: u = 409824419 + 1171*452984832 = 530855062691, B = 305772516110098, arrivals 256/283. -/
theorem cell28_arrivals :
    iter 256 305772516110098 = 1 ∧ iter 283 2751952644990881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305772516110098 ↔ P 2751952644990881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 305772516110098 ≠ iter k 2751952644990881 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1171: [0, 3, 4, 13, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1349074 ≠ iter k 12141665 ∧
    iter k 10798354 ≠ iter k 97185185 ∧
    iter k 21594898 ≠ iter k 194354081 ∧
    iter k 11052805906 ≠ iter k 99475253153 ∧
    iter k 22108466962 ≠ iter k 198976202657 ∧
    iter k 88423558930 ≠ iter k 795812030369 ∧
    iter k 305772516110098 ≠ iter k 2751952644990881 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1171

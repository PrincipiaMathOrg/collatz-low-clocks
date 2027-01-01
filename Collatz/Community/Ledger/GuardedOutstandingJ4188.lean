set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4188.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4188, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4188 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4188.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4188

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










/-- Cell 0 at j = 4188: u = 0 + 4188*2 = 8376, B = 4824658, arrivals 89/97. -/
theorem cell0_arrivals :
    iter 89 4824658 = 1 ∧ iter 97 43421921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4824658 ↔ P 43421921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 96, value 2. -/
theorem cell0_meet : iter 96 4824658 = iter 96 43421921 := by
  decide +kernel
/-- Cell 1 at j = 4188: u = 1 + 4188*4 = 16753, B = 9649810, arrivals 98/71. -/
theorem cell1_arrivals :
    iter 98 9649810 = 1 ∧ iter 71 86848289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9649810 ↔ P 86848289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9649810 ≠ iter k 86848289 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4188: u = 7 + 4188*8 = 33511, B = 19302418, arrivals 99/72. -/
theorem cell2_arrivals :
    iter 99 19302418 = 1 ∧ iter 72 173721761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19302418 ↔ P 173721761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19302418 ≠ iter k 173721761 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4188: u = 11 + 4188*16 = 67019, B = 38603026, arrivals 157/157. -/
theorem cell3_arrivals :
    iter 157 38603026 = 1 ∧ iter 157 347427233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38603026 ↔ P 347427233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 36, value 5876084. -/
theorem cell3_meet : iter 36 38603026 = iter 36 347427233 := by
  decide +kernel
/-- Cell 4 at j = 4188: u = 19 + 4188*32 = 134035, B = 77204242, arrivals 169/139. -/
theorem cell4_arrivals :
    iter 169 77204242 = 1 ∧ iter 139 694838177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77204242 ↔ P 694838177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 77204242 = iter 168 694838177 := by
  decide +kernel
/-- Cell 5 at j = 4188: u = 3 + 4188*64 = 268035, B = 154388242, arrivals 197/197. -/
theorem cell5_arrivals :
    iter 197 154388242 = 1 ∧ iter 197 1389494177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154388242 ↔ P 1389494177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 2063162. -/
theorem cell5_meet : iter 30 154388242 = iter 30 1389494177 := by
  decide +kernel
/-- Cell 6 at j = 4188: u = 99 + 4188*128 = 536163, B = 308829970, arrivals 103/103. -/
theorem cell6_arrivals :
    iter 103 308829970 = 1 ∧ iter 103 2779469729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308829970 ↔ P 2779469729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 4891304. -/
theorem cell6_meet : iter 25 308829970 = iter 25 2779469729 := by
  decide +kernel
/-- Cell 7 at j = 4188: u = 35 + 4188*256 = 1072163, B = 617565970, arrivals 199/199. -/
theorem cell7_arrivals :
    iter 199 617565970 = 1 ∧ iter 199 5558093729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617565970 ↔ P 5558093729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 61826330. -/
theorem cell7_meet : iter 16 617565970 = iter 16 5558093729 := by
  decide +kernel
/-- Cell 8 at j = 4188: u = 419 + 4188*512 = 2144675, B = 1235332882, arrivals 143/143. -/
theorem cell8_arrivals :
    iter 143 1235332882 = 1 ∧ iter 143 11117995937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1235332882 ↔ P 11117995937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 31, value 8254163. -/
theorem cell8_meet : iter 31 1235332882 = iter 31 11117995937 := by
  decide +kernel
/-- Cell 9 at j = 4188: u = 675 + 4188*1024 = 4289187, B = 2470571794, arrivals 144/144. -/
theorem cell9_arrivals :
    iter 144 2470571794 = 1 ∧ iter 144 22235146145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2470571794 ↔ P 22235146145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 125, value 200. -/
theorem cell9_meet : iter 125 2470571794 = iter 125 22235146145 := by
  decide +kernel
/-- Cell 10 at j = 4188: u = 163 + 4188*2048 = 8577187, B = 4940459794, arrivals 107/248. -/
theorem cell10_arrivals :
    iter 107 4940459794 = 1 ∧ iter 248 44464138145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4940459794 ↔ P 44464138145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4940459794 ≠ iter k 44464138145 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4188: u = 1187 + 4188*4096 = 17155235, B = 9881415442, arrivals 127/184. -/
theorem cell11_arrivals :
    iter 127 9881415442 = 1 ∧ iter 184 88932738977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9881415442 ↔ P 88932738977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9881415442 ≠ iter k 88932738977 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4188: u = 7331 + 4188*8192 = 34315427, B = 19765686034, arrivals 109/147. -/
theorem cell12_arrivals :
    iter 109 19765686034 = 1 ∧ iter 147 177891174305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19765686034 ↔ P 177891174305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 146, value 2. -/
theorem cell12_meet : iter 146 19765686034 = iter 146 177891174305 := by
  decide +kernel
/-- Cell 13 at j = 4188: u = 3235 + 4188*16384 = 68619427, B = 39524790034, arrivals 186/289. -/
theorem cell13_arrivals :
    iter 186 39524790034 = 1 ∧ iter 289 355723110305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39524790034 ↔ P 355723110305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39524790034 ≠ iter k 355723110305 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4188: u = 11427 + 4188*32768 = 137243811, B = 79052435218, arrivals 187/252. -/
theorem cell14_arrivals :
    iter 187 79052435218 = 1 ∧ iter 252 711471916961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79052435218 ↔ P 711471916961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 79052435218 ≠ iter k 711471916961 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4188: u = 27811 + 4188*131072 = 548957347, B = 316199431954, arrivals 113/254. -/
theorem cell16_arrivals :
    iter 113 316199431954 = 1 ∧ iter 254 2845794887585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316199431954 ↔ P 2845794887585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 316199431954 ≠ iter k 2845794887585 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4188: u = 224419 + 4188*262144 = 1098083491, B = 632496090898, arrivals 201/201. -/
theorem cell17_arrivals :
    iter 201 632496090898 = 1 ∧ iter 201 5692464818081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 632496090898 ↔ P 5692464818081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 113, value 860645. -/
theorem cell17_meet : iter 113 632496090898 = iter 113 5692464818081 := by
  decide +kernel
/-- Cell 18 at j = 4188: u = 93347 + 4188*524288 = 2195811491, B = 1264787418898, arrivals 191/180. -/
theorem cell18_arrivals :
    iter 191 1264787418898 = 1 ∧ iter 180 11383086770081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1264787418898 ↔ P 11383086770081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1264787418898 ≠ iter k 11383086770081 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4188: u = 409824419 + 4188*452984832 = 1897510300835, B = 1092965933281042, arrivals 242/158. -/
theorem cell28_arrivals :
    iter 242 1092965933281042 = 1 ∧ iter 158 9836693399529377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1092965933281042 ↔ P 9836693399529377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 241, value 2. -/
theorem cell28_meet : iter 241 1092965933281042 = iter 241 9836693399529377 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 4188: [1, 2, 10, 11, 13, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9649810 ≠ iter k 86848289 ∧
    iter k 19302418 ≠ iter k 173721761 ∧
    iter k 4940459794 ≠ iter k 44464138145 ∧
    iter k 9881415442 ≠ iter k 88932738977 ∧
    iter k 39524790034 ≠ iter k 355723110305 ∧
    iter k 79052435218 ≠ iter k 711471916961 ∧
    iter k 316199431954 ≠ iter k 2845794887585 ∧
    iter k 1264787418898 ≠ iter k 11383086770081 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4188

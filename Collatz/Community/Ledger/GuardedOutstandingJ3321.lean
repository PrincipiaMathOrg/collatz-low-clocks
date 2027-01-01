set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3321.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3321, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3321 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3321.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3321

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










/-- Cell 0 at j = 3321: u = 0 + 3321*2 = 6642, B = 3825874, arrivals 84/60. -/
theorem cell0_arrivals :
    iter 84 3825874 = 1 ∧ iter 60 34432865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3825874 ↔ P 34432865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 83, value 2. -/
theorem cell0_meet : iter 83 3825874 = iter 83 34432865 := by
  decide +kernel
/-- Cell 1 at j = 3321: u = 1 + 3321*4 = 13285, B = 7652242, arrivals 161/134. -/
theorem cell1_arrivals :
    iter 161 7652242 = 1 ∧ iter 134 68870177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7652242 ↔ P 68870177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7652242 ≠ iter k 68870177 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3321: u = 7 + 3321*8 = 26575, B = 15307282, arrivals 86/124. -/
theorem cell2_arrivals :
    iter 86 15307282 = 1 ∧ iter 124 137765537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15307282 ↔ P 137765537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 15307282 = iter 123 137765537 := by
  decide +kernel
/-- Cell 3 at j = 3321: u = 11 + 3321*16 = 53147, B = 30612754, arrivals 87/163. -/
theorem cell3_arrivals :
    iter 87 30612754 = 1 ∧ iter 163 275514785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30612754 ↔ P 275514785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 162, value 2. -/
theorem cell3_meet : iter 162 30612754 = iter 162 275514785 := by
  decide +kernel
/-- Cell 4 at j = 3321: u = 19 + 3321*32 = 106291, B = 61223698, arrivals 210/210. -/
theorem cell4_arrivals :
    iter 210 61223698 = 1 ∧ iter 210 551013281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61223698 ↔ P 551013281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 48, value 184295. -/
theorem cell4_meet : iter 48 61223698 = iter 48 551013281 := by
  decide +kernel
/-- Cell 5 at j = 3321: u = 3 + 3321*64 = 212547, B = 122427154, arrivals 127/111. -/
theorem cell5_arrivals :
    iter 127 122427154 = 1 ∧ iter 111 1101844385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122427154 ↔ P 1101844385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 126, value 2. -/
theorem cell5_meet : iter 126 122427154 = iter 126 1101844385 := by
  decide +kernel
/-- Cell 6 at j = 3321: u = 99 + 3321*128 = 425187, B = 244907794, arrivals 204/204. -/
theorem cell6_arrivals :
    iter 204 244907794 = 1 ∧ iter 204 2204170145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244907794 ↔ P 2204170145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 27583238. -/
theorem cell6_meet : iter 19 244907794 = iter 19 2204170145 := by
  decide +kernel
/-- Cell 7 at j = 3321: u = 35 + 3321*256 = 850211, B = 489721618, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 489721618 = 1 ∧ iter 91 4407494561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489721618 ↔ P 4407494561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 73541189. -/
theorem cell7_meet : iter 17 489721618 = iter 17 4407494561 := by
  decide +kernel
/-- Cell 8 at j = 3321: u = 419 + 3321*512 = 1700771, B = 979644178, arrivals 206/206. -/
theorem cell8_arrivals :
    iter 206 979644178 = 1 ∧ iter 206 8816797601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 979644178 ↔ P 8816797601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 107, value 3161. -/
theorem cell8_meet : iter 107 979644178 = iter 107 8816797601 := by
  decide +kernel
/-- Cell 9 at j = 3321: u = 675 + 3321*1024 = 3401379, B = 1959194386, arrivals 207/207. -/
theorem cell9_arrivals :
    iter 207 1959194386 = 1 ∧ iter 207 17632749473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1959194386 ↔ P 17632749473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 17454413. -/
theorem cell9_meet : iter 29 1959194386 = iter 29 17632749473 := by
  decide +kernel
/-- Cell 10 at j = 3321: u = 163 + 3321*2048 = 6801571, B = 3917704978, arrivals 162/162. -/
theorem cell10_arrivals :
    iter 162 3917704978 = 1 ∧ iter 162 35259344801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3917704978 ↔ P 35259344801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 116, value 668. -/
theorem cell10_meet : iter 116 3917704978 = iter 116 35259344801 := by
  decide +kernel
/-- Cell 11 at j = 3321: u = 1187 + 3321*4096 = 13604003, B = 7835905810, arrivals 98/98. -/
theorem cell11_arrivals :
    iter 98 7835905810 = 1 ∧ iter 98 70523152289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7835905810 ↔ P 70523152289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 124106456. -/
theorem cell11_meet : iter 25 7835905810 = iter 25 70523152289 := by
  decide +kernel
/-- Cell 12 at j = 3321: u = 7331 + 3321*8192 = 27212963, B = 15674666770, arrivals 164/134. -/
theorem cell12_arrivals :
    iter 164 15674666770 = 1 ∧ iter 134 141072000929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15674666770 ↔ P 141072000929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 2. -/
theorem cell12_meet : iter 163 15674666770 = iter 163 141072000929 := by
  decide +kernel
/-- Cell 13 at j = 3321: u = 3235 + 3321*16384 = 54414499, B = 31342751506, arrivals 165/154. -/
theorem cell13_arrivals :
    iter 165 31342751506 = 1 ∧ iter 154 282084763553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31342751506 ↔ P 282084763553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31342751506 ≠ iter k 282084763553 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3321: u = 11427 + 3321*32768 = 108833955, B = 62688358162, arrivals 147/239. -/
theorem cell14_arrivals :
    iter 147 62688358162 = 1 ∧ iter 239 564195223457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62688358162 ↔ P 564195223457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 238, value 2. -/
theorem cell14_meet : iter 238 62688358162 = iter 238 564195223457 := by
  decide +kernel
/-- Cell 16 at j = 3321: u = 27811 + 3321*131072 = 435317923, B = 250743123730, arrivals 138/168. -/
theorem cell16_arrivals :
    iter 138 250743123730 = 1 ∧ iter 168 2256688113569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250743123730 ↔ P 2256688113569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 167, value 2. -/
theorem cell16_meet : iter 167 250743123730 = iter 167 2256688113569 := by
  decide +kernel
/-- Cell 17 at j = 3321: u = 224419 + 3321*262144 = 870804643, B = 501583474450, arrivals 215/112. -/
theorem cell17_arrivals :
    iter 215 501583474450 = 1 ∧ iter 112 4514251270049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501583474450 ↔ P 4514251270049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 501583474450 ≠ iter k 4514251270049 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3321: u = 93347 + 3321*524288 = 1741253795, B = 1002962186002, arrivals 170/300. -/
theorem cell18_arrivals :
    iter 170 1002962186002 = 1 ∧ iter 300 9026659674017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1002962186002 ↔ P 9026659674017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 299, value 2. -/
theorem cell18_meet : iter 299 1002962186002 = iter 299 9026659674017 := by
  decide +kernel
/-- Cell 28 at j = 3321: u = 409824419 + 3321*452984832 = 1504772451491, B = 866748932058898, arrivals 248/248. -/
theorem cell28_arrivals :
    iter 248 866748932058898 = 1 ∧ iter 248 7800740388530081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 866748932058898 ↔ P 7800740388530081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 134, value 15185. -/
theorem cell28_meet : iter 134 866748932058898 = iter 134 7800740388530081 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3321: [1, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7652242 ≠ iter k 68870177 ∧
    iter k 31342751506 ≠ iter k 282084763553 ∧
    iter k 501583474450 ≠ iter k 4514251270049 :=
  ⟨cell1_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3321

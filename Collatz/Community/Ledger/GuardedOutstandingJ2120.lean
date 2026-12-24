set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2120.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2120, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2120 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2120.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2120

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










/-- Cell 0 at j = 2120: u = 0 + 2120*2 = 4240, B = 2442322, arrivals 45/115. -/
theorem cell0_arrivals :
    iter 45 2442322 = 1 ∧ iter 115 21980897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2442322 ↔ P 21980897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 114, value 2. -/
theorem cell0_meet : iter 114 2442322 = iter 114 21980897 := by
  decide +kernel
/-- Cell 1 at j = 2120: u = 1 + 2120*4 = 8481, B = 4885138, arrivals 78/100. -/
theorem cell1_arrivals :
    iter 78 4885138 = 1 ∧ iter 100 43966241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4885138 ↔ P 43966241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 99, value 2. -/
theorem cell1_meet : iter 99 4885138 = iter 99 43966241 := by
  decide +kernel
/-- Cell 2 at j = 2120: u = 7 + 2120*8 = 16967, B = 9773074, arrivals 147/201. -/
theorem cell2_arrivals :
    iter 147 9773074 = 1 ∧ iter 201 87957665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9773074 ↔ P 87957665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 200, value 2. -/
theorem cell2_meet : iter 200 9773074 = iter 200 87957665 := by
  decide +kernel
/-- Cell 3 at j = 2120: u = 11 + 2120*16 = 33931, B = 19544338, arrivals 175/118. -/
theorem cell3_arrivals :
    iter 175 19544338 = 1 ∧ iter 118 175899041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19544338 ↔ P 175899041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19544338 ≠ iter k 175899041 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2120: u = 19 + 2120*32 = 67859, B = 39086866, arrivals 119/222. -/
theorem cell4_arrivals :
    iter 119 39086866 = 1 ∧ iter 222 351781793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39086866 ↔ P 351781793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39086866 ≠ iter k 351781793 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2120: u = 3 + 2120*64 = 135683, B = 78153490, arrivals 139/120. -/
theorem cell5_arrivals :
    iter 139 78153490 = 1 ∧ iter 120 703381409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78153490 ↔ P 703381409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 78153490 ≠ iter k 703381409 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2120: u = 99 + 2120*128 = 271459, B = 156360466, arrivals 151/178. -/
theorem cell6_arrivals :
    iter 151 156360466 = 1 ∧ iter 178 1407244193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156360466 ↔ P 1407244193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 156360466 ≠ iter k 1407244193 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2120: u = 35 + 2120*256 = 542755, B = 312626962, arrivals 141/141. -/
theorem cell7_arrivals :
    iter 141 312626962 = 1 ∧ iter 141 2813642657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312626962 ↔ P 2813642657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 31297997. -/
theorem cell7_meet : iter 16 312626962 = iter 16 2813642657 := by
  decide +kernel
/-- Cell 8 at j = 2120: u = 419 + 2120*512 = 1085859, B = 625454866, arrivals 123/123. -/
theorem cell8_arrivals :
    iter 123 625454866 = 1 ∧ iter 123 5629093793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 625454866 ↔ P 5629093793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 46962083. -/
theorem cell8_meet : iter 18 625454866 = iter 18 5629093793 := by
  decide +kernel
/-- Cell 9 at j = 2120: u = 675 + 2120*1024 = 2171555, B = 1250815762, arrivals 124/124. -/
theorem cell9_arrivals :
    iter 124 1250815762 = 1 ∧ iter 124 11257341857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1250815762 ↔ P 11257341857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 89, value 1991. -/
theorem cell9_meet : iter 89 1250815762 = iter 89 11257341857 := by
  decide +kernel
/-- Cell 10 at j = 2120: u = 163 + 2120*2048 = 4341923, B = 2500947730, arrivals 144/182. -/
theorem cell10_arrivals :
    iter 144 2500947730 = 1 ∧ iter 182 22508529569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2500947730 ↔ P 22508529569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 181, value 2. -/
theorem cell10_meet : iter 181 2500947730 = iter 181 22508529569 := by
  decide +kernel
/-- Cell 11 at j = 2120: u = 1187 + 2120*4096 = 8684707, B = 5002391314, arrivals 221/221. -/
theorem cell11_arrivals :
    iter 221 5002391314 = 1 ∧ iter 221 45021521825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5002391314 ↔ P 45021521825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 116, value 206759. -/
theorem cell11_meet : iter 116 5002391314 = iter 116 45021521825 := by
  decide +kernel
/-- Cell 12 at j = 2120: u = 7331 + 2120*8192 = 17374371, B = 10007637778, arrivals 165/154. -/
theorem cell12_arrivals :
    iter 165 10007637778 = 1 ∧ iter 154 90068740001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10007637778 ↔ P 90068740001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10007637778 ≠ iter k 90068740001 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2120: u = 3235 + 2120*16384 = 34737315, B = 20008693522, arrivals 112/158. -/
theorem cell13_arrivals :
    iter 112 20008693522 = 1 ∧ iter 158 180078241697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20008693522 ↔ P 180078241697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 157, value 2. -/
theorem cell13_meet : iter 157 20008693522 = iter 157 180078241697 := by
  decide +kernel
/-- Cell 14 at j = 2120: u = 11427 + 2120*32768 = 69479587, B = 40020242194, arrivals 159/159. -/
theorem cell14_arrivals :
    iter 159 40020242194 = 1 ∧ iter 159 360182179745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40020242194 ↔ P 360182179745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 29, value 118846433. -/
theorem cell14_meet : iter 29 40020242194 = iter 29 360182179745 := by
  decide +kernel
/-- Cell 16 at j = 2120: u = 27811 + 2120*131072 = 277900451, B = 160070659858, arrivals 188/234. -/
theorem cell16_arrivals :
    iter 188 160070659858 = 1 ∧ iter 234 1440635938721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160070659858 ↔ P 1440635938721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 233, value 2. -/
theorem cell16_meet : iter 233 160070659858 = iter 233 1440635938721 := by
  decide +kernel
/-- Cell 17 at j = 2120: u = 224419 + 2120*262144 = 555969699, B = 320238546706, arrivals 235/235. -/
theorem cell17_arrivals :
    iter 235 320238546706 = 1 ∧ iter 235 2882146920353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320238546706 ↔ P 2882146920353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 65, value 16084370. -/
theorem cell17_meet : iter 65 320238546706 = iter 65 2882146920353 := by
  decide +kernel
/-- Cell 18 at j = 2120: u = 93347 + 2120*524288 = 1111583907, B = 640272330514, arrivals 163/133. -/
theorem cell18_arrivals :
    iter 163 640272330514 = 1 ∧ iter 133 5762450974625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 640272330514 ↔ P 5762450974625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 162, value 2. -/
theorem cell18_meet : iter 162 640272330514 = iter 162 5762450974625 := by
  decide +kernel
/-- Cell 28 at j = 2120: u = 409824419 + 2120*452984832 = 960737668259, B = 553384896917266, arrivals 241/241. -/
theorem cell28_arrivals :
    iter 241 553384896917266 = 1 ∧ iter 241 4980464072255393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553384896917266 ↔ P 4980464072255393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 173323535006. -/
theorem cell28_meet : iter 37 553384896917266 = iter 37 4980464072255393 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2120: [3, 4, 5, 6, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19544338 ≠ iter k 175899041 ∧
    iter k 39086866 ≠ iter k 351781793 ∧
    iter k 78153490 ≠ iter k 703381409 ∧
    iter k 156360466 ≠ iter k 1407244193 ∧
    iter k 10007637778 ≠ iter k 90068740001 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2120

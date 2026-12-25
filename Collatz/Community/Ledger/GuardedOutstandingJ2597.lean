set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2597.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2597, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2597 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2597.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2597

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










/-- Cell 0 at j = 2597: u = 0 + 2597*2 = 5194, B = 2991826, arrivals 77/77. -/
theorem cell0_arrivals :
    iter 77 2991826 = 1 ∧ iter 77 26926433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2991826 ↔ P 26926433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 36, value 16868. -/
theorem cell0_meet : iter 36 2991826 = iter 36 26926433 := by
  decide +kernel
/-- Cell 1 at j = 2597: u = 1 + 2597*4 = 10389, B = 5984146, arrivals 56/78. -/
theorem cell1_arrivals :
    iter 56 5984146 = 1 ∧ iter 78 53857313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5984146 ↔ P 53857313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 77, value 2. -/
theorem cell1_meet : iter 77 5984146 = iter 77 53857313 := by
  decide +kernel
/-- Cell 2 at j = 2597: u = 7 + 2597*8 = 20783, B = 11971090, arrivals 95/79. -/
theorem cell2_arrivals :
    iter 95 11971090 = 1 ∧ iter 79 107739809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11971090 ↔ P 107739809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 94, value 2. -/
theorem cell2_meet : iter 94 11971090 = iter 94 107739809 := by
  decide +kernel
/-- Cell 3 at j = 2597: u = 11 + 2597*16 = 41563, B = 23940370, arrivals 112/80. -/
theorem cell3_arrivals :
    iter 112 23940370 = 1 ∧ iter 80 215463329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23940370 ↔ P 215463329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 111, value 2. -/
theorem cell3_meet : iter 111 23940370 = iter 111 215463329 := by
  decide +kernel
/-- Cell 4 at j = 2597: u = 19 + 2597*32 = 83123, B = 47878930, arrivals 208/105. -/
theorem cell4_arrivals :
    iter 208 47878930 = 1 ∧ iter 105 430910369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47878930 ↔ P 430910369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 47878930 ≠ iter k 430910369 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2597: u = 3 + 2597*64 = 166211, B = 95737618, arrivals 255/209. -/
theorem cell5_arrivals :
    iter 255 95737618 = 1 ∧ iter 209 861638561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95737618 ↔ P 861638561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 254, value 2. -/
theorem cell5_meet : iter 254 95737618 = iter 254 861638561 := by
  decide +kernel
/-- Cell 6 at j = 2597: u = 99 + 2597*128 = 332515, B = 191528722, arrivals 256/256. -/
theorem cell6_arrivals :
    iter 256 191528722 = 1 ∧ iter 256 1723758497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191528722 ↔ P 1723758497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 81903575. -/
theorem cell6_meet : iter 25 191528722 = iter 25 1723758497 := by
  decide +kernel
/-- Cell 7 at j = 2597: u = 35 + 2597*256 = 664867, B = 382963474, arrivals 192/84. -/
theorem cell7_arrivals :
    iter 192 382963474 = 1 ∧ iter 84 3446671265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382963474 ↔ P 3446671265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 191, value 2. -/
theorem cell7_meet : iter 191 382963474 = iter 191 3446671265 := by
  decide +kernel
/-- Cell 8 at j = 2597: u = 419 + 2597*512 = 1330083, B = 766127890, arrivals 109/212. -/
theorem cell8_arrivals :
    iter 109 766127890 = 1 ∧ iter 212 6895151009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 766127890 ↔ P 6895151009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 766127890 ≠ iter k 6895151009 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2597: u = 675 + 2597*1024 = 2660003, B = 1532161810, arrivals 118/86. -/
theorem cell9_arrivals :
    iter 118 1532161810 = 1 ∧ iter 86 13789456289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1532161810 ↔ P 13789456289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 117, value 2. -/
theorem cell9_meet : iter 117 1532161810 = iter 117 13789456289 := by
  decide +kernel
/-- Cell 10 at j = 2597: u = 163 + 2597*2048 = 5318819, B = 3063639826, arrivals 187/176. -/
theorem cell10_arrivals :
    iter 187 3063639826 = 1 ∧ iter 176 27572758433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3063639826 ↔ P 27572758433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3063639826 ≠ iter k 27572758433 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2597: u = 1187 + 2597*4096 = 10638499, B = 6127775506, arrivals 112/196. -/
theorem cell11_arrivals :
    iter 112 6127775506 = 1 ∧ iter 196 55149979553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6127775506 ↔ P 55149979553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 195, value 2. -/
theorem cell11_meet : iter 195 6127775506 = iter 195 55149979553 := by
  decide +kernel
/-- Cell 12 at j = 2597: u = 7331 + 2597*8192 = 21281955, B = 12258406162, arrivals 178/170. -/
theorem cell12_arrivals :
    iter 178 12258406162 = 1 ∧ iter 170 110325655457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12258406162 ↔ P 110325655457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 177, value 2. -/
theorem cell12_meet : iter 177 12258406162 = iter 177 110325655457 := by
  decide +kernel
/-- Cell 13 at j = 2597: u = 3235 + 2597*16384 = 42552483, B = 24510230290, arrivals 190/90. -/
theorem cell13_arrivals :
    iter 190 24510230290 = 1 ∧ iter 90 220592072609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24510230290 ↔ P 220592072609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 189, value 2. -/
theorem cell13_meet : iter 189 24510230290 = iter 189 220592072609 := by
  decide +kernel
/-- Cell 14 at j = 2597: u = 11427 + 2597*32768 = 85109923, B = 49023315730, arrivals 191/199. -/
theorem cell14_arrivals :
    iter 191 49023315730 = 1 ∧ iter 199 441209841569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49023315730 ↔ P 441209841569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 198, value 2. -/
theorem cell14_meet : iter 198 49023315730 = iter 198 441209841569 := by
  decide +kernel
/-- Cell 16 at j = 2597: u = 27811 + 2597*131072 = 340421795, B = 196082954002, arrivals 193/128. -/
theorem cell16_arrivals :
    iter 193 196082954002 = 1 ∧ iter 128 1764746586017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196082954002 ↔ P 1764746586017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 196082954002 ≠ iter k 1764746586017 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2597: u = 224419 + 2597*262144 = 681012387, B = 392263134994, arrivals 183/202. -/
theorem cell17_arrivals :
    iter 183 392263134994 = 1 ∧ iter 202 3530368214945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392263134994 ↔ P 3530368214945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 392263134994 ≠ iter k 3530368214945 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2597: u = 93347 + 2597*524288 = 1361669283, B = 784321507090, arrivals 130/249. -/
theorem cell18_arrivals :
    iter 130 784321507090 = 1 ∧ iter 249 7058893563809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 784321507090 ↔ P 7058893563809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 784321507090 ≠ iter k 7058893563809 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2597: u = 409824419 + 2597*452984832 = 1176811433123, B = 677843385478930, arrivals 254/254. -/
theorem cell28_arrivals :
    iter 254 677843385478930 = 1 ∧ iter 254 6100590469310369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 677843385478930 ↔ P 6100590469310369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 97, value 3071019116. -/
theorem cell28_meet : iter 97 677843385478930 = iter 97 6100590469310369 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2597: [4, 8, 10, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 47878930 ≠ iter k 430910369 ∧
    iter k 766127890 ≠ iter k 6895151009 ∧
    iter k 3063639826 ≠ iter k 27572758433 ∧
    iter k 196082954002 ≠ iter k 1764746586017 ∧
    iter k 392263134994 ≠ iter k 3530368214945 ∧
    iter k 784321507090 ≠ iter k 7058893563809 :=
  ⟨cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2597

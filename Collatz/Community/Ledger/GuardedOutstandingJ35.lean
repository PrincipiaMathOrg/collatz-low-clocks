set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 35.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 35, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 35 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 35.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ35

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










/-- Cell 0 at j = 35: u = 0 + 35*2 = 70, B = 40402, arrivals 60/98. -/
theorem cell0_arrivals :
    iter 60 40402 = 1 ∧ iter 98 363617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40402 ↔ P 363617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 97, value 2. -/
theorem cell0_meet : iter 97 40402 = iter 97 363617 := by
  decide +kernel
/-- Cell 1 at j = 35: u = 1 + 35*4 = 141, B = 81298, arrivals 91/118. -/
theorem cell1_arrivals :
    iter 91 81298 = 1 ∧ iter 118 731681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81298 ↔ P 731681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 81298 ≠ iter k 731681 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 35: u = 7 + 35*8 = 287, B = 165394, arrivals 108/108. -/
theorem cell2_arrivals :
    iter 108 165394 = 1 ∧ iter 108 1488545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165394 ↔ P 1488545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 51, value 45380. -/
theorem cell2_meet : iter 51 165394 = iter 51 1488545 := by
  decide +kernel
/-- Cell 3 at j = 35: u = 11 + 35*16 = 571, B = 328978, arrivals 93/82. -/
theorem cell3_arrivals :
    iter 93 328978 = 1 ∧ iter 82 2960801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328978 ↔ P 2960801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 328978 ≠ iter k 2960801 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 35: u = 19 + 35*32 = 1139, B = 656146, arrivals 121/83. -/
theorem cell4_arrivals :
    iter 121 656146 = 1 ∧ iter 83 5905313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 656146 ↔ P 5905313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 120, value 2. -/
theorem cell4_meet : iter 120 656146 = iter 120 5905313 := by
  decide +kernel
/-- Cell 5 at j = 35: u = 3 + 35*64 = 2243, B = 1292050, arrivals 141/87. -/
theorem cell5_arrivals :
    iter 141 1292050 = 1 ∧ iter 87 11628449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1292050 ↔ P 11628449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 140, value 2. -/
theorem cell5_meet : iter 140 1292050 = iter 140 11628449 := by
  decide +kernel
/-- Cell 6 at j = 35: u = 99 + 35*128 = 4579, B = 2637586, arrivals 207/66. -/
theorem cell6_arrivals :
    iter 207 2637586 = 1 ∧ iter 66 23738273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2637586 ↔ P 23738273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 2637586 ≠ iter k 23738273 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 35: u = 35 + 35*256 = 8995, B = 5181202, arrivals 143/189. -/
theorem cell7_arrivals :
    iter 143 5181202 = 1 ∧ iter 189 46630817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5181202 ↔ P 46630817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 188, value 2. -/
theorem cell7_meet : iter 188 5181202 = iter 188 46630817 := by
  decide +kernel
/-- Cell 8 at j = 35: u = 419 + 35*512 = 18339, B = 10563346, arrivals 87/152. -/
theorem cell8_arrivals :
    iter 87 10563346 = 1 ∧ iter 152 95070113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10563346 ↔ P 95070113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 10563346 ≠ iter k 95070113 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 35: u = 675 + 35*1024 = 36515, B = 21032722, arrivals 88/145. -/
theorem cell9_arrivals :
    iter 88 21032722 = 1 ∧ iter 145 189294497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21032722 ↔ P 189294497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 21032722 ≠ iter k 189294497 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 35: u = 163 + 35*2048 = 71843, B = 41381650, arrivals 73/184. -/
theorem cell10_arrivals :
    iter 73 41381650 = 1 ∧ iter 184 372434849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41381650 ↔ P 372434849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 41381650 ≠ iter k 372434849 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 35: u = 1187 + 35*4096 = 144547, B = 83259154, arrivals 93/109. -/
theorem cell11_arrivals :
    iter 93 83259154 = 1 ∧ iter 109 749332385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83259154 ↔ P 749332385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 108, value 2. -/
theorem cell11_meet : iter 108 83259154 = iter 108 749332385 := by
  decide +kernel
/-- Cell 12 at j = 35: u = 7331 + 35*8192 = 294051, B = 169373458, arrivals 129/118. -/
theorem cell12_arrivals :
    iter 129 169373458 = 1 ∧ iter 118 1524361121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169373458 ↔ P 1524361121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 169373458 ≠ iter k 1524361121 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 35: u = 3235 + 35*16384 = 576675, B = 332164882, arrivals 214/214. -/
theorem cell13_arrivals :
    iter 214 332164882 = 1 ∧ iter 214 2989483937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332164882 ↔ P 2989483937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 148, value 47. -/
theorem cell13_meet : iter 148 332164882 = iter 148 2989483937 := by
  decide +kernel
/-- Cell 14 at j = 35: u = 11427 + 35*32768 = 1158307, B = 667184914, arrivals 158/150. -/
theorem cell14_arrivals :
    iter 158 667184914 = 1 ∧ iter 150 6004664225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 667184914 ↔ P 6004664225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 157, value 2. -/
theorem cell14_meet : iter 157 667184914 = iter 157 6004664225 := by
  decide +kernel
/-- Cell 16 at j = 35: u = 27811 + 35*131072 = 4615331, B = 2658430738, arrivals 128/128. -/
theorem cell16_arrivals :
    iter 128 2658430738 = 1 ∧ iter 128 23925876641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2658430738 ↔ P 23925876641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 7894631. -/
theorem cell16_meet : iter 29 2658430738 = iter 29 23925876641 := by
  decide +kernel
/-- Cell 17 at j = 35: u = 224419 + 35*262144 = 9399459, B = 5414088466, arrivals 191/126. -/
theorem cell17_arrivals :
    iter 191 5414088466 = 1 ∧ iter 126 48726796193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5414088466 ↔ P 48726796193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 5414088466 ≠ iter k 48726796193 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 35: u = 93347 + 35*524288 = 18443427, B = 10623414034, arrivals 127/192. -/
theorem cell18_arrivals :
    iter 127 10623414034 = 1 ∧ iter 192 95610726305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10623414034 ↔ P 95610726305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 10623414034 ≠ iter k 95610726305 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 35: u = 409824419 + 35*452984832 = 16264293539, B = 9368233078546, arrivals 186/186. -/
theorem cell28_arrivals :
    iter 186 9368233078546 = 1 ∧ iter 186 84314097706913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9368233078546 ↔ P 84314097706913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 128, value 3503. -/
theorem cell28_meet : iter 128 9368233078546 = iter 128 84314097706913 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 35: [1, 3, 6, 8, 9, 10, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 81298 ≠ iter k 731681 ∧
    iter k 328978 ≠ iter k 2960801 ∧
    iter k 2637586 ≠ iter k 23738273 ∧
    iter k 10563346 ≠ iter k 95070113 ∧
    iter k 21032722 ≠ iter k 189294497 ∧
    iter k 41381650 ≠ iter k 372434849 ∧
    iter k 169373458 ≠ iter k 1524361121 ∧
    iter k 5414088466 ≠ iter k 48726796193 ∧
    iter k 10623414034 ≠ iter k 95610726305 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ35

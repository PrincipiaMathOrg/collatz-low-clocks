set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2069.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2069, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2069 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2069.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2069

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










/-- Cell 0 at j = 2069: u = 0 + 2069*2 = 4138, B = 2383570, arrivals 69/83. -/
theorem cell0_arrivals :
    iter 69 2383570 = 1 ∧ iter 83 21452129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2383570 ↔ P 21452129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 82, value 2. -/
theorem cell0_meet : iter 82 2383570 = iter 82 21452129 := by
  decide +kernel
/-- Cell 1 at j = 2069: u = 1 + 2069*4 = 8277, B = 4767634, arrivals 192/192. -/
theorem cell1_arrivals :
    iter 192 4767634 = 1 ∧ iter 192 42908705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4767634 ↔ P 42908705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 56, value 40871. -/
theorem cell1_meet : iter 56 4767634 = iter 56 42908705 := by
  decide +kernel
/-- Cell 2 at j = 2069: u = 7 + 2069*8 = 16559, B = 9538066, arrivals 101/101. -/
theorem cell2_arrivals :
    iter 101 9538066 = 1 ∧ iter 101 85842593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9538066 ↔ P 85842593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 56, value 27254. -/
theorem cell2_meet : iter 56 9538066 = iter 56 85842593 := by
  decide +kernel
/-- Cell 3 at j = 2069: u = 11 + 2069*16 = 33115, B = 19074322, arrivals 121/175. -/
theorem cell3_arrivals :
    iter 121 19074322 = 1 ∧ iter 175 171668897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19074322 ↔ P 171668897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 174, value 2. -/
theorem cell3_meet : iter 174 19074322 = iter 174 171668897 := by
  decide +kernel
/-- Cell 4 at j = 2069: u = 19 + 2069*32 = 66227, B = 38146834, arrivals 157/157. -/
theorem cell4_arrivals :
    iter 157 38146834 = 1 ∧ iter 157 343321505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38146834 ↔ P 343321505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 99, value 3503. -/
theorem cell4_meet : iter 99 38146834 = iter 99 343321505 := by
  decide +kernel
/-- Cell 5 at j = 2069: u = 3 + 2069*64 = 132419, B = 76273426, arrivals 177/196. -/
theorem cell5_arrivals :
    iter 177 76273426 = 1 ∧ iter 196 686460833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76273426 ↔ P 686460833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 76273426 ≠ iter k 686460833 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2069: u = 99 + 2069*128 = 264931, B = 152600338, arrivals 178/178. -/
theorem cell6_arrivals :
    iter 178 152600338 = 1 ∧ iter 178 1373403041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152600338 ↔ P 1373403041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 46, value 1837415. -/
theorem cell6_meet : iter 46 152600338 = iter 46 1373403041 := by
  decide +kernel
/-- Cell 7 at j = 2069: u = 35 + 2069*256 = 529699, B = 305106706, arrivals 90/103. -/
theorem cell7_arrivals :
    iter 90 305106706 = 1 ∧ iter 103 2745960353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305106706 ↔ P 2745960353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 305106706 ≠ iter k 2745960353 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2069: u = 419 + 2069*512 = 1059747, B = 610414354, arrivals 107/107. -/
theorem cell8_arrivals :
    iter 107 610414354 = 1 ∧ iter 107 5493729185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610414354 ↔ P 5493729185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 25780934. -/
theorem cell8_meet : iter 22 610414354 = iter 22 5493729185 := by
  decide +kernel
/-- Cell 9 at j = 2069: u = 675 + 2069*1024 = 2119331, B = 1220734738, arrivals 124/135. -/
theorem cell9_arrivals :
    iter 124 1220734738 = 1 ∧ iter 135 10986612641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1220734738 ↔ P 10986612641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1220734738 ≠ iter k 10986612641 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2069: u = 163 + 2069*2048 = 4237475, B = 2440785682, arrivals 109/109. -/
theorem cell10_arrivals :
    iter 109 2440785682 = 1 ∧ iter 109 21967071137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2440785682 ↔ P 21967071137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 46, value 3265418. -/
theorem cell10_meet : iter 46 2440785682 = iter 46 21967071137 := by
  decide +kernel
/-- Cell 11 at j = 2069: u = 1187 + 2069*4096 = 8475811, B = 4882067218, arrivals 183/183. -/
theorem cell11_arrivals :
    iter 183 4882067218 = 1 ∧ iter 183 43938604961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4882067218 ↔ P 43938604961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 64, value 163478. -/
theorem cell11_meet : iter 64 4882067218 = iter 64 43938604961 := by
  decide +kernel
/-- Cell 12 at j = 2069: u = 7331 + 2069*8192 = 16956579, B = 9766989586, arrivals 111/130. -/
theorem cell12_arrivals :
    iter 111 9766989586 = 1 ∧ iter 130 87902906273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9766989586 ↔ P 87902906273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9766989586 ≠ iter k 87902906273 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2069: u = 3235 + 2069*16384 = 33901731, B = 19527397138, arrivals 193/112. -/
theorem cell13_arrivals :
    iter 193 19527397138 = 1 ∧ iter 112 175746574241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19527397138 ↔ P 175746574241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19527397138 ≠ iter k 175746574241 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2069: u = 11427 + 2069*32768 = 67808419, B = 39057649426, arrivals 186/97. -/
theorem cell14_arrivals :
    iter 186 39057649426 = 1 ∧ iter 97 351518844833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39057649426 ↔ P 351518844833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 39057649426 ≠ iter k 351518844833 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2069: u = 27811 + 2069*131072 = 271215779, B = 156220288786, arrivals 142/234. -/
theorem cell16_arrivals :
    iter 142 156220288786 = 1 ∧ iter 234 1405982599073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156220288786 ↔ P 1405982599073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 233, value 2. -/
theorem cell16_meet : iter 233 156220288786 = iter 233 1405982599073 := by
  decide +kernel
/-- Cell 17 at j = 2069: u = 224419 + 2069*262144 = 542600355, B = 312537804562, arrivals 189/208. -/
theorem cell17_arrivals :
    iter 189 312537804562 = 1 ∧ iter 208 2812840241057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312537804562 ↔ P 2812840241057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 312537804562 ≠ iter k 2812840241057 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2069: u = 93347 + 2069*524288 = 1084845219, B = 624870846226, arrivals 198/171. -/
theorem cell18_arrivals :
    iter 198 624870846226 = 1 ∧ iter 171 5623837616033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 624870846226 ↔ P 5623837616033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 624870846226 ≠ iter k 5623837616033 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2069: u = 409824419 + 2069*452984832 = 937635441827, B = 540078014492434, arrivals 141/176. -/
theorem cell28_arrivals :
    iter 141 540078014492434 = 1 ∧ iter 176 4860702130431905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540078014492434 ↔ P 4860702130431905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 540078014492434 ≠ iter k 4860702130431905 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2069: [5, 7, 9, 12, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 76273426 ≠ iter k 686460833 ∧
    iter k 305106706 ≠ iter k 2745960353 ∧
    iter k 1220734738 ≠ iter k 10986612641 ∧
    iter k 9766989586 ≠ iter k 87902906273 ∧
    iter k 19527397138 ≠ iter k 175746574241 ∧
    iter k 39057649426 ≠ iter k 351518844833 ∧
    iter k 312537804562 ≠ iter k 2812840241057 ∧
    iter k 624870846226 ≠ iter k 5623837616033 ∧
    iter k 540078014492434 ≠ iter k 4860702130431905 :=
  ⟨cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2069

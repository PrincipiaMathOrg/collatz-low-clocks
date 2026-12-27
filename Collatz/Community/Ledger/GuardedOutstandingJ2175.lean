set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2175.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2175, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2175 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2175.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2175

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










/-- Cell 0 at j = 2175: u = 0 + 2175*2 = 4350, B = 2505682, arrivals 104/123. -/
theorem cell0_arrivals :
    iter 104 2505682 = 1 ∧ iter 123 22551137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2505682 ↔ P 22551137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2505682 ≠ iter k 22551137 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2175: u = 1 + 2175*4 = 8701, B = 5011858, arrivals 62/200. -/
theorem cell1_arrivals :
    iter 62 5011858 = 1 ∧ iter 200 45106721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5011858 ↔ P 45106721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 199, value 2. -/
theorem cell1_meet : iter 199 5011858 = iter 199 45106721 := by
  decide +kernel
/-- Cell 2 at j = 2175: u = 7 + 2175*8 = 17407, B = 10026514, arrivals 60/98. -/
theorem cell2_arrivals :
    iter 60 10026514 = 1 ∧ iter 98 90238625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10026514 ↔ P 90238625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 97, value 2. -/
theorem cell2_meet : iter 97 10026514 = iter 97 90238625 := by
  decide +kernel
/-- Cell 3 at j = 2175: u = 11 + 2175*16 = 34811, B = 20051218, arrivals 80/126. -/
theorem cell3_arrivals :
    iter 80 20051218 = 1 ∧ iter 126 180460961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20051218 ↔ P 180460961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 125, value 2. -/
theorem cell3_meet : iter 125 20051218 = iter 125 180460961 := by
  decide +kernel
/-- Cell 4 at j = 2175: u = 19 + 2175*32 = 69619, B = 40100626, arrivals 62/127. -/
theorem cell4_arrivals :
    iter 62 40100626 = 1 ∧ iter 127 360905633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40100626 ↔ P 360905633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 40100626 ≠ iter k 360905633 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2175: u = 3 + 2175*64 = 139203, B = 80181010, arrivals 109/204. -/
theorem cell5_arrivals :
    iter 109 80181010 = 1 ∧ iter 204 721629089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80181010 ↔ P 721629089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 80181010 ≠ iter k 721629089 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2175: u = 99 + 2175*128 = 278499, B = 160415506, arrivals 83/83. -/
theorem cell6_arrivals :
    iter 83 160415506 = 1 ∧ iter 83 1443739553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160415506 ↔ P 1443739553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 48, value 17885. -/
theorem cell6_meet : iter 48 160415506 = iter 48 1443739553 := by
  decide +kernel
/-- Cell 7 at j = 2175: u = 35 + 2175*256 = 556835, B = 320737042, arrivals 290/290. -/
theorem cell7_arrivals :
    iter 290 320737042 = 1 ∧ iter 290 2886633377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320737042 ↔ P 2886633377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 72247322. -/
theorem cell7_meet : iter 18 320737042 = iter 18 2886633377 := by
  decide +kernel
/-- Cell 8 at j = 2175: u = 419 + 2175*512 = 1114019, B = 641675026, arrivals 150/131. -/
theorem cell8_arrivals :
    iter 150 641675026 = 1 ∧ iter 131 5775075233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 641675026 ↔ P 5775075233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 641675026 ≠ iter k 5775075233 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2175: u = 675 + 2175*1024 = 2227875, B = 1283256082, arrivals 116/132. -/
theorem cell9_arrivals :
    iter 116 1283256082 = 1 ∧ iter 132 11549304737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1283256082 ↔ P 11549304737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 131, value 2. -/
theorem cell9_meet : iter 131 1283256082 = iter 131 11549304737 := by
  decide +kernel
/-- Cell 10 at j = 2175: u = 163 + 2175*2048 = 4454563, B = 2565828370, arrivals 133/190. -/
theorem cell10_arrivals :
    iter 133 2565828370 = 1 ∧ iter 190 23092455329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2565828370 ↔ P 23092455329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2565828370 ≠ iter k 23092455329 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2175: u = 1187 + 2175*4096 = 8909987, B = 5132152594, arrivals 210/134. -/
theorem cell11_arrivals :
    iter 210 5132152594 = 1 ∧ iter 134 46189373345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5132152594 ↔ P 46189373345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 209, value 2. -/
theorem cell11_meet : iter 209 5132152594 = iter 209 46189373345 := by
  decide +kernel
/-- Cell 12 at j = 2175: u = 7331 + 2175*8192 = 17824931, B = 10267160338, arrivals 154/103. -/
theorem cell12_arrivals :
    iter 154 10267160338 = 1 ∧ iter 103 92404443041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10267160338 ↔ P 92404443041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10267160338 ≠ iter k 92404443041 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2175: u = 3235 + 2175*16384 = 35638435, B = 20527738642, arrivals 136/174. -/
theorem cell13_arrivals :
    iter 136 20527738642 = 1 ∧ iter 174 184749647777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20527738642 ↔ P 184749647777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 173, value 2. -/
theorem cell13_meet : iter 173 20527738642 = iter 173 184749647777 := by
  decide +kernel
/-- Cell 14 at j = 2175: u = 11427 + 2175*32768 = 71281827, B = 41058332434, arrivals 202/286. -/
theorem cell14_arrivals :
    iter 202 41058332434 = 1 ∧ iter 286 369524991905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41058332434 ↔ P 369524991905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 285, value 2. -/
theorem cell14_meet : iter 285 41058332434 = iter 285 369524991905 := by
  decide +kernel
/-- Cell 16 at j = 2175: u = 27811 + 2175*131072 = 285109411, B = 164223020818, arrivals 123/177. -/
theorem cell16_arrivals :
    iter 123 164223020818 = 1 ∧ iter 177 1478007187361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164223020818 ↔ P 1478007187361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 176, value 2. -/
theorem cell16_meet : iter 176 164223020818 = iter 176 1478007187361 := by
  decide +kernel
/-- Cell 17 at j = 2175: u = 224419 + 2175*262144 = 570387619, B = 328543268626, arrivals 178/178. -/
theorem cell17_arrivals :
    iter 178 328543268626 = 1 ∧ iter 178 2956889417633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328543268626 ↔ P 2956889417633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 51, value 123621545. -/
theorem cell17_meet : iter 51 328543268626 = iter 51 2956889417633 := by
  decide +kernel
/-- Cell 18 at j = 2175: u = 93347 + 2175*524288 = 1140419747, B = 656881774354, arrivals 217/217. -/
theorem cell18_arrivals :
    iter 217 656881774354 = 1 ∧ iter 217 5911935969185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 656881774354 ↔ P 5911935969185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 105, value 34877. -/
theorem cell18_meet : iter 105 656881774354 = iter 105 5911935969185 := by
  decide +kernel
/-- Cell 28 at j = 2175: u = 409824419 + 2175*452984832 = 985651834019, B = 567735456395026, arrivals 211/211. -/
theorem cell28_arrivals :
    iter 211 567735456395026 = 1 ∧ iter 211 5109619107555233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567735456395026 ↔ P 5109619107555233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 158, value 8507. -/
theorem cell28_meet : iter 158 567735456395026 = iter 158 5109619107555233 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2175: [0, 4, 5, 8, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2505682 ≠ iter k 22551137 ∧
    iter k 40100626 ≠ iter k 360905633 ∧
    iter k 80181010 ≠ iter k 721629089 ∧
    iter k 641675026 ≠ iter k 5775075233 ∧
    iter k 2565828370 ≠ iter k 23092455329 ∧
    iter k 10267160338 ≠ iter k 92404443041 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2175

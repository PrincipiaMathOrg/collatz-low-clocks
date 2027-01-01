set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3464.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3464, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3464 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3464.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3464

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










/-- Cell 0 at j = 3464: u = 0 + 3464*2 = 6928, B = 3990610, arrivals 95/111. -/
theorem cell0_arrivals :
    iter 95 3990610 = 1 ∧ iter 111 35915489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3990610 ↔ P 35915489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 110, value 2. -/
theorem cell0_meet : iter 110 3990610 = iter 110 35915489 := by
  decide +kernel
/-- Cell 1 at j = 3464: u = 1 + 3464*4 = 13857, B = 7981714, arrivals 253/58. -/
theorem cell1_arrivals :
    iter 253 7981714 = 1 ∧ iter 58 71835425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7981714 ↔ P 71835425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7981714 ≠ iter k 71835425 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3464: u = 7 + 3464*8 = 27719, B = 15966226, arrivals 86/124. -/
theorem cell2_arrivals :
    iter 86 15966226 = 1 ∧ iter 124 143696033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15966226 ↔ P 143696033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 15966226 = iter 123 143696033 := by
  decide +kernel
/-- Cell 3 at j = 3464: u = 11 + 3464*16 = 55435, B = 31930642, arrivals 152/255. -/
theorem cell3_arrivals :
    iter 152 31930642 = 1 ∧ iter 255 287375777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31930642 ↔ P 287375777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31930642 ≠ iter k 287375777 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3464: u = 19 + 3464*32 = 110867, B = 63859474, arrivals 191/118. -/
theorem cell4_arrivals :
    iter 191 63859474 = 1 ∧ iter 118 574735265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63859474 ↔ P 574735265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 63859474 ≠ iter k 574735265 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3464: u = 3 + 3464*64 = 221699, B = 127698706, arrivals 84/84. -/
theorem cell5_arrivals :
    iter 84 127698706 = 1 ∧ iter 84 1149288353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127698706 ↔ P 1149288353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 72, value 452. -/
theorem cell5_meet : iter 72 127698706 = iter 72 1149288353 := by
  decide +kernel
/-- Cell 6 at j = 3464: u = 99 + 3464*128 = 443491, B = 255450898, arrivals 117/117. -/
theorem cell6_arrivals :
    iter 117 255450898 = 1 ∧ iter 117 2299058081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255450898 ↔ P 2299058081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 10789004. -/
theorem cell6_meet : iter 22 255450898 = iter 22 2299058081 := by
  decide +kernel
/-- Cell 7 at j = 3464: u = 35 + 3464*256 = 886819, B = 510807826, arrivals 86/86. -/
theorem cell7_arrivals :
    iter 86 510807826 = 1 ∧ iter 86 4597270433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510807826 ↔ P 4597270433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 51138461. -/
theorem cell7_meet : iter 16 510807826 = iter 16 4597270433 := by
  decide +kernel
/-- Cell 8 at j = 3464: u = 419 + 3464*512 = 1773987, B = 1021816594, arrivals 171/171. -/
theorem cell8_arrivals :
    iter 171 1021816594 = 1 ∧ iter 171 9196349345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1021816594 ↔ P 9196349345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 76722779. -/
theorem cell8_meet : iter 18 1021816594 = iter 18 9196349345 := by
  decide +kernel
/-- Cell 9 at j = 3464: u = 675 + 3464*1024 = 3547811, B = 2043539218, arrivals 104/104. -/
theorem cell9_arrivals :
    iter 104 2043539218 = 1 ∧ iter 104 18391852961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2043539218 ↔ P 18391852961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 43154579. -/
theorem cell9_meet : iter 23 2043539218 = iter 23 18391852961 := by
  decide +kernel
/-- Cell 10 at j = 3464: u = 163 + 3464*2048 = 7094435, B = 4086394642, arrivals 262/216. -/
theorem cell10_arrivals :
    iter 262 4086394642 = 1 ∧ iter 216 36777551777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4086394642 ↔ P 36777551777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 261, value 2. -/
theorem cell10_meet : iter 261 4086394642 = iter 261 36777551777 := by
  decide +kernel
/-- Cell 11 at j = 3464: u = 1187 + 3464*4096 = 14189731, B = 8173285138, arrivals 122/122. -/
theorem cell11_arrivals :
    iter 122 8173285138 = 1 ∧ iter 122 73559566241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8173285138 ↔ P 73559566241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 73, value 129890. -/
theorem cell11_meet : iter 73 8173285138 = iter 73 73559566241 := by
  decide +kernel
/-- Cell 12 at j = 3464: u = 7331 + 3464*8192 = 28384419, B = 16349425426, arrivals 153/134. -/
theorem cell12_arrivals :
    iter 153 16349425426 = 1 ∧ iter 134 147144828833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16349425426 ↔ P 147144828833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16349425426 ≠ iter k 147144828833 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3464: u = 3235 + 3464*16384 = 56757411, B = 32692268818, arrivals 200/181. -/
theorem cell13_arrivals :
    iter 200 32692268818 = 1 ∧ iter 181 294230419361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32692268818 ↔ P 294230419361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32692268818 ≠ iter k 294230419361 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3464: u = 11427 + 3464*32768 = 113519779, B = 65387392786, arrivals 125/125. -/
theorem cell14_arrivals :
    iter 125 65387392786 = 1 ∧ iter 125 588486535073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65387392786 ↔ P 588486535073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 37, value 61439195. -/
theorem cell14_meet : iter 37 65387392786 = iter 37 588486535073 := by
  decide +kernel
/-- Cell 16 at j = 3464: u = 27811 + 3464*131072 = 454061219, B = 261539262226, arrivals 95/176. -/
theorem cell16_arrivals :
    iter 95 261539262226 = 1 ∧ iter 176 2353853360033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261539262226 ↔ P 2353853360033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 261539262226 ≠ iter k 2353853360033 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3464: u = 224419 + 3464*262144 = 908291235, B = 523175751442, arrivals 139/139. -/
theorem cell17_arrivals :
    iter 139 523175751442 = 1 ∧ iter 139 4708581762977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523175751442 ↔ P 4708581762977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 115, value 2198. -/
theorem cell17_meet : iter 115 523175751442 = iter 115 4708581762977 := by
  decide +kernel
/-- Cell 18 at j = 3464: u = 93347 + 3464*524288 = 1816226979, B = 1046146739986, arrivals 205/232. -/
theorem cell18_arrivals :
    iter 205 1046146739986 = 1 ∧ iter 232 9415320659873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1046146739986 ↔ P 9415320659873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1046146739986 ≠ iter k 9415320659873 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3464: u = 409824419 + 3464*452984832 = 1569549282467, B = 904060386701074, arrivals 275/256. -/
theorem cell28_arrivals :
    iter 275 904060386701074 = 1 ∧ iter 256 8136543480309665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 904060386701074 ↔ P 8136543480309665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 904060386701074 ≠ iter k 8136543480309665 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3464: [1, 3, 4, 12, 13, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7981714 ≠ iter k 71835425 ∧
    iter k 31930642 ≠ iter k 287375777 ∧
    iter k 63859474 ≠ iter k 574735265 ∧
    iter k 16349425426 ≠ iter k 147144828833 ∧
    iter k 32692268818 ≠ iter k 294230419361 ∧
    iter k 261539262226 ≠ iter k 2353853360033 ∧
    iter k 1046146739986 ≠ iter k 9415320659873 ∧
    iter k 904060386701074 ≠ iter k 8136543480309665 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3464

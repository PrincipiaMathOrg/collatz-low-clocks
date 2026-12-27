set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 65.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 65, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 65 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 65.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ65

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










/-- Cell 0 at j = 65: u = 0 + 65*2 = 130, B = 74962, arrivals 64/110. -/
theorem cell0_arrivals :
    iter 64 74962 = 1 ∧ iter 110 674657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74962 ↔ P 674657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 109, value 2. -/
theorem cell0_meet : iter 109 74962 = iter 109 674657 := by
  decide +kernel
/-- Cell 1 at j = 65: u = 1 + 65*4 = 261, B = 150418, arrivals 76/60. -/
theorem cell1_arrivals :
    iter 76 150418 = 1 ∧ iter 60 1353761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150418 ↔ P 1353761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 75, value 2. -/
theorem cell1_meet : iter 75 150418 = iter 75 1353761 := by
  decide +kernel
/-- Cell 2 at j = 65: u = 7 + 65*8 = 527, B = 303634, arrivals 58/104. -/
theorem cell2_arrivals :
    iter 58 303634 = 1 ∧ iter 104 2732705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303634 ↔ P 2732705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 103, value 2. -/
theorem cell2_meet : iter 103 303634 = iter 103 2732705 := by
  decide +kernel
/-- Cell 3 at j = 65: u = 11 + 65*16 = 1051, B = 605458, arrivals 197/151. -/
theorem cell3_arrivals :
    iter 197 605458 = 1 ∧ iter 151 5449121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605458 ↔ P 5449121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 196, value 2. -/
theorem cell3_meet : iter 196 605458 = iter 196 5449121 := by
  decide +kernel
/-- Cell 4 at j = 65: u = 19 + 65*32 = 2099, B = 1209106, arrivals 76/217. -/
theorem cell4_arrivals :
    iter 76 1209106 = 1 ∧ iter 217 10881953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1209106 ↔ P 10881953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1209106 ≠ iter k 10881953 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 65: u = 3 + 65*64 = 4163, B = 2397970, arrivals 69/80. -/
theorem cell5_arrivals :
    iter 69 2397970 = 1 ∧ iter 80 21581729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2397970 ↔ P 21581729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 2397970 ≠ iter k 21581729 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 65: u = 99 + 65*128 = 8419, B = 4849426, arrivals 135/78. -/
theorem cell6_arrivals :
    iter 135 4849426 = 1 ∧ iter 78 43644833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4849426 ↔ P 43644833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 4849426 ≠ iter k 43644833 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 65: u = 35 + 65*256 = 16675, B = 9604882, arrivals 128/128. -/
theorem cell7_arrivals :
    iter 128 9604882 = 1 ∧ iter 128 86443937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9604882 ↔ P 86443937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 1442360. -/
theorem cell7_meet : iter 17 9604882 = iter 17 86443937 := by
  decide +kernel
/-- Cell 8 at j = 65: u = 419 + 65*512 = 33699, B = 19410706, arrivals 118/118. -/
theorem cell8_arrivals :
    iter 118 19410706 = 1 ∧ iter 118 174696353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19410706 ↔ P 174696353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 3689165. -/
theorem cell8_meet : iter 23 19410706 = iter 23 174696353 := by
  decide +kernel
/-- Cell 9 at j = 65: u = 675 + 65*1024 = 67235, B = 38727442, arrivals 92/119. -/
theorem cell9_arrivals :
    iter 92 38727442 = 1 ∧ iter 119 348546977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38727442 ↔ P 348546977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 38727442 ≠ iter k 348546977 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 65: u = 163 + 65*2048 = 133283, B = 76771090, arrivals 69/150. -/
theorem cell10_arrivals :
    iter 69 76771090 = 1 ∧ iter 150 690939809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76771090 ↔ P 690939809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 76771090 ≠ iter k 690939809 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 65: u = 1187 + 65*4096 = 267427, B = 154038034, arrivals 102/140. -/
theorem cell11_arrivals :
    iter 102 154038034 = 1 ∧ iter 140 1386342305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154038034 ↔ P 1386342305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 139, value 2. -/
theorem cell11_meet : iter 139 154038034 = iter 139 1386342305 := by
  decide +kernel
/-- Cell 12 at j = 65: u = 7331 + 65*8192 = 539811, B = 310931218, arrivals 68/160. -/
theorem cell12_arrivals :
    iter 68 310931218 = 1 ∧ iter 160 2798380961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310931218 ↔ P 2798380961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 159, value 2. -/
theorem cell12_meet : iter 159 310931218 = iter 159 2798380961 := by
  decide +kernel
/-- Cell 13 at j = 65: u = 3235 + 65*16384 = 1068195, B = 615280402, arrivals 172/107. -/
theorem cell13_arrivals :
    iter 172 615280402 = 1 ∧ iter 107 5537523617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615280402 ↔ P 5537523617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 615280402 ≠ iter k 5537523617 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 65: u = 11427 + 65*32768 = 2141347, B = 1233415954, arrivals 105/170. -/
theorem cell14_arrivals :
    iter 105 1233415954 = 1 ∧ iter 170 11100743585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1233415954 ↔ P 11100743585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 1233415954 ≠ iter k 11100743585 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 65: u = 27811 + 65*131072 = 8547491, B = 4923354898, arrivals 75/129. -/
theorem cell16_arrivals :
    iter 75 4923354898 = 1 ∧ iter 129 44310194081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4923354898 ↔ P 44310194081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 128, value 2. -/
theorem cell16_meet : iter 128 4923354898 = iter 128 44310194081 := by
  decide +kernel
/-- Cell 17 at j = 65: u = 224419 + 65*262144 = 17263779, B = 9943936786, arrivals 165/203. -/
theorem cell17_arrivals :
    iter 165 9943936786 = 1 ∧ iter 203 89495431073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9943936786 ↔ P 89495431073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 202, value 2. -/
theorem cell17_meet : iter 202 9943936786 = iter 202 89495431073 := by
  decide +kernel
/-- Cell 18 at j = 65: u = 93347 + 65*524288 = 34172067, B = 19683110674, arrivals 212/177. -/
theorem cell18_arrivals :
    iter 212 19683110674 = 1 ∧ iter 177 177147996065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19683110674 ↔ P 177147996065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 19683110674 ≠ iter k 177147996065 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 65: u = 409824419 + 65*452984832 = 29853838499, B = 17195810975506, arrivals 236/236. -/
theorem cell28_arrivals :
    iter 236 17195810975506 = 1 ∧ iter 236 154762298779553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17195810975506 ↔ P 154762298779553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 1009843724. -/
theorem cell28_meet : iter 41 17195810975506 = iter 41 154762298779553 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 65: [4, 5, 6, 9, 10, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1209106 ≠ iter k 10881953 ∧
    iter k 2397970 ≠ iter k 21581729 ∧
    iter k 4849426 ≠ iter k 43644833 ∧
    iter k 38727442 ≠ iter k 348546977 ∧
    iter k 76771090 ≠ iter k 690939809 ∧
    iter k 615280402 ≠ iter k 5537523617 ∧
    iter k 1233415954 ≠ iter k 11100743585 ∧
    iter k 19683110674 ≠ iter k 177147996065 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ65

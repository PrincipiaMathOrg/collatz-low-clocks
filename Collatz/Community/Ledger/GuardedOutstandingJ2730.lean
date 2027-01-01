set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2730.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2730, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2730 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2730.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2730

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










/-- Cell 0 at j = 2730: u = 0 + 2730*2 = 5460, B = 3145042, arrivals 155/117. -/
theorem cell0_arrivals :
    iter 155 3145042 = 1 ∧ iter 117 28305377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3145042 ↔ P 28305377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 154, value 2. -/
theorem cell0_meet : iter 154 3145042 = iter 154 28305377 := by
  decide +kernel
/-- Cell 1 at j = 2730: u = 1 + 2730*4 = 10921, B = 6290578, arrivals 91/118. -/
theorem cell1_arrivals :
    iter 91 6290578 = 1 ∧ iter 118 56615201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6290578 ↔ P 56615201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6290578 ≠ iter k 56615201 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2730: u = 7 + 2730*8 = 21847, B = 12583954, arrivals 73/73. -/
theorem cell2_arrivals :
    iter 73 12583954 = 1 ∧ iter 73 113255585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12583954 ↔ P 113255585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 35, value 47297. -/
theorem cell2_meet : iter 35 12583954 = iter 35 113255585 := by
  decide +kernel
/-- Cell 3 at j = 2730: u = 11 + 2730*16 = 43691, B = 25166098, arrivals 93/93. -/
theorem cell3_arrivals :
    iter 93 25166098 = 1 ∧ iter 93 226494881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25166098 ↔ P 226494881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 2690450. -/
theorem cell3_meet : iter 27 25166098 = iter 27 226494881 := by
  decide +kernel
/-- Cell 4 at j = 2730: u = 19 + 2730*32 = 87379, B = 50330386, arrivals 94/151. -/
theorem cell4_arrivals :
    iter 94 50330386 = 1 ∧ iter 151 452973473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50330386 ↔ P 452973473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 50330386 ≠ iter k 452973473 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2730: u = 3 + 2730*64 = 174723, B = 100640530, arrivals 122/95. -/
theorem cell5_arrivals :
    iter 122 100640530 = 1 ∧ iter 95 905764769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100640530 ↔ P 905764769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 100640530 ≠ iter k 905764769 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2730: u = 99 + 2730*128 = 349539, B = 201334546, arrivals 115/77. -/
theorem cell6_arrivals :
    iter 115 201334546 = 1 ∧ iter 77 1812010913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201334546 ↔ P 1812010913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 114, value 2. -/
theorem cell6_meet : iter 114 201334546 = iter 114 1812010913 := by
  decide +kernel
/-- Cell 7 at j = 2730: u = 35 + 2730*256 = 698915, B = 402575122, arrivals 116/124. -/
theorem cell7_arrivals :
    iter 116 402575122 = 1 ∧ iter 124 3623176097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402575122 ↔ P 3623176097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 123, value 2. -/
theorem cell7_meet : iter 123 402575122 = iter 123 3623176097 := by
  decide +kernel
/-- Cell 8 at j = 2730: u = 419 + 2730*512 = 1398179, B = 805351186, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 805351186 = 1 ∧ iter 117 7248160673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 805351186 ↔ P 7248160673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 204084704. -/
theorem cell8_meet : iter 21 805351186 = iter 21 7248160673 := by
  decide +kernel
/-- Cell 9 at j = 2730: u = 675 + 2730*1024 = 2796195, B = 1610608402, arrivals 126/126. -/
theorem cell9_arrivals :
    iter 126 1610608402 = 1 ∧ iter 126 14495475617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1610608402 ↔ P 14495475617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 66, value 1092080. -/
theorem cell9_meet : iter 66 1610608402 = iter 66 14495475617 := by
  decide +kernel
/-- Cell 10 at j = 2730: u = 163 + 2730*2048 = 5591203, B = 3220533010, arrivals 157/127. -/
theorem cell10_arrivals :
    iter 157 3220533010 = 1 ∧ iter 127 28984797089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3220533010 ↔ P 28984797089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 156, value 2. -/
theorem cell10_meet : iter 156 3220533010 = iter 156 28984797089 := by
  decide +kernel
/-- Cell 11 at j = 2730: u = 1187 + 2730*4096 = 11183267, B = 6441561874, arrivals 128/166. -/
theorem cell11_arrivals :
    iter 128 6441561874 = 1 ∧ iter 166 57974056865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6441561874 ↔ P 57974056865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 165, value 2. -/
theorem cell11_meet : iter 165 6441561874 = iter 165 57974056865 := by
  decide +kernel
/-- Cell 12 at j = 2730: u = 7331 + 2730*8192 = 22371491, B = 12885978898, arrivals 205/205. -/
theorem cell12_arrivals :
    iter 205 12885978898 = 1 ∧ iter 205 115973810081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12885978898 ↔ P 115973810081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 98, value 87572. -/
theorem cell12_meet : iter 98 12885978898 = iter 98 115973810081 := by
  decide +kernel
/-- Cell 13 at j = 2730: u = 3235 + 2730*16384 = 44731555, B = 25765375762, arrivals 130/114. -/
theorem cell13_arrivals :
    iter 130 25765375762 = 1 ∧ iter 114 231888381857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25765375762 ↔ P 231888381857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 129, value 2. -/
theorem cell13_meet : iter 129 25765375762 = iter 129 231888381857 := by
  decide +kernel
/-- Cell 14 at j = 2730: u = 11427 + 2730*32768 = 89468067, B = 51533606674, arrivals 356/180. -/
theorem cell14_arrivals :
    iter 356 51533606674 = 1 ∧ iter 180 463802460065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51533606674 ↔ P 463802460065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 355, value 2. -/
theorem cell14_meet : iter 355 51533606674 = iter 355 463802460065 := by
  decide +kernel
/-- Cell 16 at j = 2730: u = 27811 + 2730*131072 = 357854371, B = 206124117778, arrivals 185/185. -/
theorem cell16_arrivals :
    iter 185 206124117778 = 1 ∧ iter 185 1855117060001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206124117778 ↔ P 1855117060001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 114772151. -/
theorem cell16_meet : iter 33 206124117778 = iter 33 1855117060001 := by
  decide +kernel
/-- Cell 17 at j = 2730: u = 224419 + 2730*262144 = 715877539, B = 412345462546, arrivals 218/340. -/
theorem cell17_arrivals :
    iter 218 412345462546 = 1 ∧ iter 340 3711109162913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412345462546 ↔ P 3711109162913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 339, value 2. -/
theorem cell17_meet : iter 339 412345462546 = iter 339 3711109162913 := by
  decide +kernel
/-- Cell 18 at j = 2730: u = 93347 + 2730*524288 = 1431399587, B = 824486162194, arrivals 154/135. -/
theorem cell18_arrivals :
    iter 154 824486162194 = 1 ∧ iter 135 7420375459745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 824486162194 ↔ P 7420375459745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 824486162194 ≠ iter k 7420375459745 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2730: u = 409824419 + 2730*452984832 = 1237058415779, B = 712545647488786, arrivals 208/189. -/
theorem cell28_arrivals :
    iter 208 712545647488786 = 1 ∧ iter 189 6412910827399073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 712545647488786 ↔ P 6412910827399073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 712545647488786 ≠ iter k 6412910827399073 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2730: [1, 4, 5, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6290578 ≠ iter k 56615201 ∧
    iter k 50330386 ≠ iter k 452973473 ∧
    iter k 100640530 ≠ iter k 905764769 ∧
    iter k 824486162194 ≠ iter k 7420375459745 ∧
    iter k 712545647488786 ≠ iter k 6412910827399073 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2730

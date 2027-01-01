set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3869.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3869, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3869 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3869.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3869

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










/-- Cell 0 at j = 3869: u = 0 + 3869*2 = 7738, B = 4457170, arrivals 119/203. -/
theorem cell0_arrivals :
    iter 119 4457170 = 1 ∧ iter 203 40114529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4457170 ↔ P 40114529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 202, value 2. -/
theorem cell0_meet : iter 202 4457170 = iter 202 40114529 := by
  decide +kernel
/-- Cell 1 at j = 3869: u = 1 + 3869*4 = 15477, B = 8914834, arrivals 63/120. -/
theorem cell1_arrivals :
    iter 63 8914834 = 1 ∧ iter 120 80233505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8914834 ↔ P 80233505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8914834 ≠ iter k 80233505 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3869: u = 7 + 3869*8 = 30959, B = 17832466, arrivals 121/186. -/
theorem cell2_arrivals :
    iter 121 17832466 = 1 ∧ iter 186 160492193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17832466 ↔ P 160492193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17832466 ≠ iter k 160492193 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3869: u = 11 + 3869*16 = 61915, B = 35663122, arrivals 84/84. -/
theorem cell3_arrivals :
    iter 84 35663122 = 1 ∧ iter 84 320968097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35663122 ↔ P 320968097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 34, value 2412701. -/
theorem cell3_meet : iter 34 35663122 = iter 34 320968097 := by
  decide +kernel
/-- Cell 4 at j = 3869: u = 19 + 3869*32 = 123827, B = 71324434, arrivals 169/142. -/
theorem cell4_arrivals :
    iter 169 71324434 = 1 ∧ iter 142 641919905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71324434 ↔ P 641919905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71324434 ≠ iter k 641919905 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3869: u = 3 + 3869*64 = 247619, B = 142628626, arrivals 151/132. -/
theorem cell5_arrivals :
    iter 151 142628626 = 1 ∧ iter 132 1283657633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142628626 ↔ P 1283657633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 142628626 ≠ iter k 1283657633 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3869: u = 99 + 3869*128 = 495331, B = 285310738, arrivals 171/133. -/
theorem cell6_arrivals :
    iter 171 285310738 = 1 ∧ iter 133 2567796641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285310738 ↔ P 2567796641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 170, value 2. -/
theorem cell6_meet : iter 170 285310738 = iter 170 2567796641 := by
  decide +kernel
/-- Cell 7 at j = 3869: u = 35 + 3869*256 = 990499, B = 570527506, arrivals 145/134. -/
theorem cell7_arrivals :
    iter 145 570527506 = 1 ∧ iter 134 5134747553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570527506 ↔ P 5134747553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 570527506 ≠ iter k 5134747553 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3869: u = 419 + 3869*512 = 1981347, B = 1141255954, arrivals 173/173. -/
theorem cell8_arrivals :
    iter 173 1141255954 = 1 ∧ iter 173 10271303585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1141255954 ↔ P 10271303585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 43, value 329796380. -/
theorem cell8_meet : iter 43 1141255954 = iter 43 10271303585 := by
  decide +kernel
/-- Cell 9 at j = 3869: u = 675 + 3869*1024 = 3962531, B = 2282417938, arrivals 193/74. -/
theorem cell9_arrivals :
    iter 193 2282417938 = 1 ∧ iter 74 20541761441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2282417938 ↔ P 20541761441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2282417938 ≠ iter k 20541761441 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3869: u = 163 + 3869*2048 = 7923875, B = 4564152082, arrivals 129/232. -/
theorem cell10_arrivals :
    iter 129 4564152082 = 1 ∧ iter 232 41077368737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4564152082 ↔ P 41077368737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4564152082 ≠ iter k 41077368737 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3869: u = 1187 + 3869*4096 = 15848611, B = 9128800018, arrivals 138/138. -/
theorem cell11_arrivals :
    iter 138 9128800018 = 1 ∧ iter 138 82159200161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9128800018 ↔ P 82159200161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 274482818. -/
theorem cell11_meet : iter 32 9128800018 = iter 32 82159200161 := by
  decide +kernel
/-- Cell 12 at j = 3869: u = 7331 + 3869*8192 = 31702179, B = 18260455186, arrivals 196/280. -/
theorem cell12_arrivals :
    iter 196 18260455186 = 1 ∧ iter 280 164344096673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18260455186 ↔ P 164344096673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 279, value 2. -/
theorem cell12_meet : iter 279 18260455186 = iter 279 164344096673 := by
  decide +kernel
/-- Cell 13 at j = 3869: u = 3235 + 3869*16384 = 63392931, B = 36514328338, arrivals 140/140. -/
theorem cell13_arrivals :
    iter 140 36514328338 = 1 ∧ iter 140 328628955041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36514328338 ↔ P 328628955041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 113, value 614. -/
theorem cell13_meet : iter 113 36514328338 = iter 113 328628955041 := by
  decide +kernel
/-- Cell 14 at j = 3869: u = 11427 + 3869*32768 = 126790819, B = 73031511826, arrivals 209/114. -/
theorem cell14_arrivals :
    iter 209 73031511826 = 1 ∧ iter 114 657283606433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73031511826 ↔ P 657283606433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 73031511826 ≠ iter k 657283606433 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3869: u = 27811 + 3869*131072 = 507145379, B = 292115738386, arrivals 143/116. -/
theorem cell16_arrivals :
    iter 143 292115738386 = 1 ∧ iter 116 2629041645473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292115738386 ↔ P 2629041645473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 292115738386 ≠ iter k 2629041645473 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3869: u = 224419 + 3869*262144 = 1014459555, B = 584328703762, arrivals 144/117. -/
theorem cell17_arrivals :
    iter 144 584328703762 = 1 ∧ iter 117 5258958333857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584328703762 ↔ P 5258958333857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 584328703762 ≠ iter k 5258958333857 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3869: u = 93347 + 3869*524288 = 2028563619, B = 1168452644626, arrivals 221/221. -/
theorem cell18_arrivals :
    iter 221 1168452644626 = 1 ∧ iter 221 10516073801633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1168452644626 ↔ P 10516073801633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 128, value 318350. -/
theorem cell18_meet : iter 128 1168452644626 = iter 128 10516073801633 := by
  decide +kernel
/-- Cell 28 at j = 3869: u = 409824419 + 3869*452984832 = 1753008139427, B = 1009732688310034, arrivals 188/272. -/
theorem cell28_arrivals :
    iter 188 1009732688310034 = 1 ∧ iter 272 9087594194790305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1009732688310034 ↔ P 9087594194790305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 271, value 2. -/
theorem cell28_meet : iter 271 1009732688310034 = iter 271 9087594194790305 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3869: [1, 2, 4, 5, 7, 9, 10, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8914834 ≠ iter k 80233505 ∧
    iter k 17832466 ≠ iter k 160492193 ∧
    iter k 71324434 ≠ iter k 641919905 ∧
    iter k 142628626 ≠ iter k 1283657633 ∧
    iter k 570527506 ≠ iter k 5134747553 ∧
    iter k 2282417938 ≠ iter k 20541761441 ∧
    iter k 4564152082 ≠ iter k 41077368737 ∧
    iter k 73031511826 ≠ iter k 657283606433 ∧
    iter k 292115738386 ≠ iter k 2629041645473 ∧
    iter k 584328703762 ≠ iter k 5258958333857 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3869

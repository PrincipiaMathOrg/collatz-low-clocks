set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1357.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1357, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1357 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1357.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1357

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










/-- Cell 0 at j = 1357: u = 0 + 1357*2 = 2714, B = 1563346, arrivals 135/73. -/
theorem cell0_arrivals :
    iter 135 1563346 = 1 ∧ iter 73 14070113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1563346 ↔ P 14070113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 134, value 2. -/
theorem cell0_meet : iter 134 1563346 = iter 134 14070113 := by
  decide +kernel
/-- Cell 1 at j = 1357: u = 1 + 1357*4 = 5429, B = 3127186, arrivals 136/136. -/
theorem cell1_arrivals :
    iter 136 3127186 = 1 ∧ iter 136 28144673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3127186 ↔ P 28144673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 73, value 1343. -/
theorem cell1_meet : iter 73 3127186 = iter 73 28144673 := by
  decide +kernel
/-- Cell 2 at j = 1357: u = 7 + 1357*8 = 10863, B = 6257170, arrivals 110/129. -/
theorem cell2_arrivals :
    iter 110 6257170 = 1 ∧ iter 129 56314529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6257170 ↔ P 56314529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6257170 ≠ iter k 56314529 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1357: u = 11 + 1357*16 = 21723, B = 12512530, arrivals 103/130. -/
theorem cell3_arrivals :
    iter 103 12512530 = 1 ∧ iter 130 112612769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12512530 ↔ P 112612769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12512530 ≠ iter k 112612769 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1357: u = 19 + 1357*32 = 43443, B = 25023250, arrivals 207/93. -/
theorem cell4_arrivals :
    iter 207 25023250 = 1 ∧ iter 93 225209249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25023250 ↔ P 225209249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 206, value 2. -/
theorem cell4_meet : iter 206 25023250 = iter 206 225209249 := by
  decide +kernel
/-- Cell 5 at j = 1357: u = 3 + 1357*64 = 86851, B = 50026258, arrivals 124/178. -/
theorem cell5_arrivals :
    iter 124 50026258 = 1 ∧ iter 178 450236321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50026258 ↔ P 450236321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 177, value 2. -/
theorem cell5_meet : iter 177 50026258 = iter 177 450236321 := by
  decide +kernel
/-- Cell 6 at j = 1357: u = 99 + 1357*128 = 173795, B = 100106002, arrivals 95/79. -/
theorem cell6_arrivals :
    iter 95 100106002 = 1 ∧ iter 79 900954017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100106002 ↔ P 900954017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 94, value 2. -/
theorem cell6_meet : iter 94 100106002 = iter 94 900954017 := by
  decide +kernel
/-- Cell 7 at j = 1357: u = 35 + 1357*256 = 347427, B = 200118034, arrivals 96/80. -/
theorem cell7_arrivals :
    iter 96 200118034 = 1 ∧ iter 80 1801062305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200118034 ↔ P 1801062305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 95, value 2. -/
theorem cell7_meet : iter 95 200118034 = iter 95 1801062305 := by
  decide +kernel
/-- Cell 8 at j = 1357: u = 419 + 1357*512 = 695203, B = 400437010, arrivals 154/303. -/
theorem cell8_arrivals :
    iter 154 400437010 = 1 ∧ iter 303 3603933089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400437010 ↔ P 3603933089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 400437010 ≠ iter k 3603933089 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1357: u = 675 + 1357*1024 = 1390243, B = 800780050, arrivals 128/182. -/
theorem cell9_arrivals :
    iter 128 800780050 = 1 ∧ iter 182 7207020449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 800780050 ↔ P 7207020449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 181, value 2. -/
theorem cell9_meet : iter 181 800780050 = iter 181 7207020449 := by
  decide +kernel
/-- Cell 10 at j = 1357: u = 163 + 1357*2048 = 2779299, B = 1600876306, arrivals 210/113. -/
theorem cell10_arrivals :
    iter 210 1600876306 = 1 ∧ iter 113 14407886753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1600876306 ↔ P 14407886753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1600876306 ≠ iter k 14407886753 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1357: u = 1187 + 1357*4096 = 5559459, B = 3202248466, arrivals 146/211. -/
theorem cell11_arrivals :
    iter 146 3202248466 = 1 ∧ iter 211 28820236193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3202248466 ↔ P 28820236193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3202248466 ≠ iter k 28820236193 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1357: u = 7331 + 1357*8192 = 11123875, B = 6407352082, arrivals 147/204. -/
theorem cell12_arrivals :
    iter 147 6407352082 = 1 ∧ iter 204 57666168737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6407352082 ↔ P 57666168737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6407352082 ≠ iter k 57666168737 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1357: u = 3235 + 1357*16384 = 22236323, B = 12808122130, arrivals 148/148. -/
theorem cell13_arrivals :
    iter 148 12808122130 = 1 ∧ iter 148 115273099169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12808122130 ↔ P 115273099169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 75, value 50888. -/
theorem cell13_meet : iter 75 12808122130 = iter 75 115273099169 := by
  decide +kernel
/-- Cell 14 at j = 1357: u = 11427 + 1357*32768 = 44477603, B = 25619099410, arrivals 225/149. -/
theorem cell14_arrivals :
    iter 225 25619099410 = 1 ∧ iter 149 230571894689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25619099410 ↔ P 230571894689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 224, value 2. -/
theorem cell14_meet : iter 224 25619099410 = iter 224 230571894689 := by
  decide +kernel
/-- Cell 16 at j = 1357: u = 27811 + 1357*131072 = 177892515, B = 102466088722, arrivals 151/151. -/
theorem cell16_arrivals :
    iter 151 102466088722 = 1 ∧ iter 151 922194798497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102466088722 ↔ P 922194798497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 129, value 173. -/
theorem cell16_meet : iter 129 102466088722 = iter 129 922194798497 := by
  decide +kernel
/-- Cell 17 at j = 1357: u = 224419 + 1357*262144 = 355953827, B = 205029404434, arrivals 133/174. -/
theorem cell17_arrivals :
    iter 133 205029404434 = 1 ∧ iter 174 1845264639905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205029404434 ↔ P 1845264639905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 205029404434 ≠ iter k 1845264639905 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1357: u = 93347 + 1357*524288 = 711552163, B = 409854045970, arrivals 210/210. -/
theorem cell18_arrivals :
    iter 210 409854045970 = 1 ∧ iter 210 3688686413729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409854045970 ↔ P 3688686413729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 71, value 2894825. -/
theorem cell18_meet : iter 71 409854045970 = iter 71 3688686413729 := by
  decide +kernel
/-- Cell 28 at j = 1357: u = 409824419 + 1357*452984832 = 615110241443, B = 354303499071250, arrivals 318/215. -/
theorem cell28_arrivals :
    iter 318 354303499071250 = 1 ∧ iter 215 3188731491641249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354303499071250 ↔ P 3188731491641249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 354303499071250 ≠ iter k 3188731491641249 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1357: [2, 3, 8, 10, 11, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6257170 ≠ iter k 56314529 ∧
    iter k 12512530 ≠ iter k 112612769 ∧
    iter k 400437010 ≠ iter k 3603933089 ∧
    iter k 1600876306 ≠ iter k 14407886753 ∧
    iter k 3202248466 ≠ iter k 28820236193 ∧
    iter k 6407352082 ≠ iter k 57666168737 ∧
    iter k 205029404434 ≠ iter k 1845264639905 ∧
    iter k 354303499071250 ≠ iter k 3188731491641249 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1357

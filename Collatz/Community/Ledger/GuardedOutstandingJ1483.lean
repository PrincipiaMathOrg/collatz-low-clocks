set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1483.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1483, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1483 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1483.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1483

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










/-- Cell 0 at j = 1483: u = 0 + 1483*2 = 2966, B = 1708498, arrivals 116/97. -/
theorem cell0_arrivals :
    iter 116 1708498 = 1 ∧ iter 97 15376481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1708498 ↔ P 15376481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1708498 ≠ iter k 15376481 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1483: u = 1 + 1483*4 = 5933, B = 3417490, arrivals 71/71. -/
theorem cell1_arrivals :
    iter 71 3417490 = 1 ∧ iter 71 30757409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3417490 ↔ P 30757409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 43, value 36578. -/
theorem cell1_meet : iter 43 3417490 = iter 43 30757409 := by
  decide +kernel
/-- Cell 2 at j = 1483: u = 7 + 1483*8 = 11871, B = 6837778, arrivals 126/275. -/
theorem cell2_arrivals :
    iter 126 6837778 = 1 ∧ iter 275 61540001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6837778 ↔ P 61540001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6837778 ≠ iter k 61540001 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1483: u = 11 + 1483*16 = 23739, B = 13673746, arrivals 89/127. -/
theorem cell3_arrivals :
    iter 89 13673746 = 1 ∧ iter 127 123063713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13673746 ↔ P 123063713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 126, value 2. -/
theorem cell3_meet : iter 126 13673746 = iter 126 123063713 := by
  decide +kernel
/-- Cell 4 at j = 1483: u = 19 + 1483*32 = 47475, B = 27345682, arrivals 166/166. -/
theorem cell4_arrivals :
    iter 166 27345682 = 1 ∧ iter 166 246111137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27345682 ↔ P 246111137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 83, value 8354. -/
theorem cell4_meet : iter 83 27345682 = iter 83 246111137 := by
  decide +kernel
/-- Cell 5 at j = 1483: u = 3 + 1483*64 = 94915, B = 54671122, arrivals 167/129. -/
theorem cell5_arrivals :
    iter 167 54671122 = 1 ∧ iter 129 492040097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54671122 ↔ P 492040097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 166, value 2. -/
theorem cell5_meet : iter 166 54671122 = iter 166 492040097 := by
  decide +kernel
/-- Cell 6 at j = 1483: u = 99 + 1483*128 = 189923, B = 109395730, arrivals 130/130. -/
theorem cell6_arrivals :
    iter 130 109395730 = 1 ∧ iter 130 984561569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109395730 ↔ P 984561569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 35085737. -/
theorem cell6_meet : iter 27 109395730 = iter 27 984561569 := by
  decide +kernel
/-- Cell 7 at j = 1483: u = 35 + 1483*256 = 379683, B = 218697490, arrivals 93/169. -/
theorem cell7_arrivals :
    iter 93 218697490 = 1 ∧ iter 169 1968277409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218697490 ↔ P 1968277409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 168, value 2. -/
theorem cell7_meet : iter 168 218697490 = iter 168 1968277409 := by
  decide +kernel
/-- Cell 8 at j = 1483: u = 419 + 1483*512 = 759715, B = 437595922, arrivals 132/132. -/
theorem cell8_arrivals :
    iter 132 437595922 = 1 ∧ iter 132 3938363297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437595922 ↔ P 3938363297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 98, value 8930. -/
theorem cell8_meet : iter 98 437595922 = iter 98 3938363297 := by
  decide +kernel
/-- Cell 9 at j = 1483: u = 675 + 1483*1024 = 1519267, B = 875097874, arrivals 114/114. -/
theorem cell9_arrivals :
    iter 114 875097874 = 1 ∧ iter 114 7875880865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 875097874 ↔ P 7875880865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 65, value 131861. -/
theorem cell9_meet : iter 65 875097874 = iter 65 7875880865 := by
  decide +kernel
/-- Cell 10 at j = 1483: u = 163 + 1483*2048 = 3037347, B = 1749511954, arrivals 96/237. -/
theorem cell10_arrivals :
    iter 96 1749511954 = 1 ∧ iter 237 15745607585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1749511954 ↔ P 15745607585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1749511954 ≠ iter k 15745607585 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1483: u = 1187 + 1483*4096 = 6075555, B = 3499519762, arrivals 238/81. -/
theorem cell11_arrivals :
    iter 238 3499519762 = 1 ∧ iter 81 31495677857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3499519762 ↔ P 31495677857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3499519762 ≠ iter k 31495677857 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1483: u = 7331 + 1483*8192 = 12156067, B = 7001894674, arrivals 117/285. -/
theorem cell12_arrivals :
    iter 117 7001894674 = 1 ∧ iter 285 63017052065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7001894674 ↔ P 63017052065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 284, value 2. -/
theorem cell12_meet : iter 284 7001894674 = iter 284 63017052065 := by
  decide +kernel
/-- Cell 13 at j = 1483: u = 3235 + 1483*16384 = 24300707, B = 13997207314, arrivals 175/102. -/
theorem cell13_arrivals :
    iter 175 13997207314 = 1 ∧ iter 102 125974865825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13997207314 ↔ P 125974865825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13997207314 ≠ iter k 125974865825 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1483: u = 11427 + 1483*32768 = 48606371, B = 27997269778, arrivals 184/203. -/
theorem cell14_arrivals :
    iter 184 27997269778 = 1 ∧ iter 203 251975428001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27997269778 ↔ P 251975428001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 27997269778 ≠ iter k 251975428001 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1483: u = 27811 + 1483*131072 = 194407587, B = 111978770194, arrivals 178/178. -/
theorem cell16_arrivals :
    iter 178 111978770194 = 1 ∧ iter 178 1007808931745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111978770194 ↔ P 1007808931745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 69, value 117173. -/
theorem cell16_meet : iter 69 111978770194 = iter 69 1007808931745 := by
  decide +kernel
/-- Cell 17 at j = 1483: u = 224419 + 1483*262144 = 388983971, B = 224054767378, arrivals 141/187. -/
theorem cell17_arrivals :
    iter 141 224054767378 = 1 ∧ iter 187 2016492906401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224054767378 ↔ P 2016492906401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 186, value 2. -/
theorem cell17_meet : iter 186 224054767378 = iter 186 2016492906401 := by
  decide +kernel
/-- Cell 18 at j = 1483: u = 93347 + 1483*524288 = 777612451, B = 447904771858, arrivals 156/172. -/
theorem cell18_arrivals :
    iter 156 447904771858 = 1 ∧ iter 172 4031142946721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447904771858 ↔ P 4031142946721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 171, value 2. -/
theorem cell18_meet : iter 171 447904771858 = iter 171 4031142946721 := by
  decide +kernel
/-- Cell 28 at j = 1483: u = 409824419 + 1483*452984832 = 672186330275, B = 387179326238482, arrivals 258/258. -/
theorem cell28_arrivals :
    iter 258 387179326238482 = 1 ∧ iter 258 3484613936146337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387179326238482 ↔ P 3484613936146337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 177, value 476300. -/
theorem cell28_meet : iter 177 387179326238482 = iter 177 3484613936146337 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1483: [0, 2, 10, 11, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1708498 ≠ iter k 15376481 ∧
    iter k 6837778 ≠ iter k 61540001 ∧
    iter k 1749511954 ≠ iter k 15745607585 ∧
    iter k 3499519762 ≠ iter k 31495677857 ∧
    iter k 13997207314 ≠ iter k 125974865825 ∧
    iter k 27997269778 ≠ iter k 251975428001 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1483

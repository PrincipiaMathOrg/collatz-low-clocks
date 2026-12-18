set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 463.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 463, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 463 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 463.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ463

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










/-- Cell 0 at j = 463: u = 0 + 463*2 = 926, B = 533458, arrivals 65/135. -/
theorem cell0_arrivals :
    iter 65 533458 = 1 ∧ iter 135 4801121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533458 ↔ P 4801121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 134, value 2. -/
theorem cell0_meet : iter 134 533458 = iter 134 4801121 := by
  decide +kernel
/-- Cell 1 at j = 463: u = 1 + 463*4 = 1853, B = 1067410, arrivals 82/98. -/
theorem cell1_arrivals :
    iter 82 1067410 = 1 ∧ iter 98 9606689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1067410 ↔ P 9606689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 97, value 2. -/
theorem cell1_meet : iter 97 1067410 = iter 97 9606689 := by
  decide +kernel
/-- Cell 2 at j = 463: u = 7 + 463*8 = 3711, B = 2137618, arrivals 67/53. -/
theorem cell2_arrivals :
    iter 67 2137618 = 1 ∧ iter 53 19238561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2137618 ↔ P 19238561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 66, value 2. -/
theorem cell2_meet : iter 66 2137618 = iter 66 19238561 := by
  decide +kernel
/-- Cell 3 at j = 463: u = 11 + 463*16 = 7419, B = 4273426, arrivals 84/122. -/
theorem cell3_arrivals :
    iter 84 4273426 = 1 ∧ iter 122 38460833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4273426 ↔ P 38460833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 121, value 2. -/
theorem cell3_meet : iter 121 4273426 = iter 121 38460833 := by
  decide +kernel
/-- Cell 4 at j = 463: u = 19 + 463*32 = 14835, B = 8545042, arrivals 85/158. -/
theorem cell4_arrivals :
    iter 85 8545042 = 1 ∧ iter 158 76905377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8545042 ↔ P 76905377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8545042 ≠ iter k 76905377 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 463: u = 3 + 463*64 = 29635, B = 17069842, arrivals 102/105. -/
theorem cell5_arrivals :
    iter 102 17069842 = 1 ∧ iter 105 153628577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17069842 ↔ P 153628577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 17069842 ≠ iter k 153628577 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 463: u = 99 + 463*128 = 59363, B = 34193170, arrivals 187/103. -/
theorem cell6_arrivals :
    iter 187 34193170 = 1 ∧ iter 103 307738529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34193170 ↔ P 307738529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 186, value 2. -/
theorem cell6_meet : iter 186 34193170 = iter 186 307738529 := by
  decide +kernel
/-- Cell 7 at j = 463: u = 35 + 463*256 = 118563, B = 68292370, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 68292370 = 1 ∧ iter 142 614631329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68292370 ↔ P 614631329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 15383135. -/
theorem cell7_meet : iter 18 68292370 = iter 18 614631329 := by
  decide +kernel
/-- Cell 8 at j = 463: u = 419 + 463*512 = 237475, B = 136785682, arrivals 162/162. -/
theorem cell8_arrivals :
    iter 162 136785682 = 1 ∧ iter 162 1231071137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136785682 ↔ P 1231071137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 75, value 1631. -/
theorem cell8_meet : iter 75 136785682 = iter 75 1231071137 := by
  decide +kernel
/-- Cell 9 at j = 463: u = 675 + 463*1024 = 474787, B = 273477394, arrivals 144/163. -/
theorem cell9_arrivals :
    iter 144 273477394 = 1 ∧ iter 163 2461296545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273477394 ↔ P 2461296545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 273477394 ≠ iter k 2461296545 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 463: u = 163 + 463*2048 = 948387, B = 546270994, arrivals 145/175. -/
theorem cell10_arrivals :
    iter 145 546270994 = 1 ∧ iter 175 4916438945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546270994 ↔ P 4916438945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 546270994 = iter 174 4916438945 := by
  decide +kernel
/-- Cell 11 at j = 463: u = 1187 + 463*4096 = 1897635, B = 1093037842, arrivals 184/184. -/
theorem cell11_arrivals :
    iter 184 1093037842 = 1 ∧ iter 184 9837340577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1093037842 ↔ P 9837340577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 87, value 62606. -/
theorem cell11_meet : iter 87 1093037842 = iter 87 9837340577 := by
  decide +kernel
/-- Cell 12 at j = 463: u = 7331 + 463*8192 = 3800227, B = 2188930834, arrivals 109/269. -/
theorem cell12_arrivals :
    iter 109 2188930834 = 1 ∧ iter 269 19700377505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2188930834 ↔ P 19700377505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 268, value 2. -/
theorem cell12_meet : iter 268 2188930834 = iter 268 19700377505 := by
  decide +kernel
/-- Cell 13 at j = 463: u = 3235 + 463*16384 = 7589027, B = 4371279634, arrivals 129/140. -/
theorem cell13_arrivals :
    iter 129 4371279634 = 1 ∧ iter 140 39341516705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4371279634 ↔ P 39341516705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4371279634 ≠ iter k 39341516705 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 463: u = 11427 + 463*32768 = 15183011, B = 8745414418, arrivals 149/163. -/
theorem cell14_arrivals :
    iter 149 8745414418 = 1 ∧ iter 163 78708729761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8745414418 ↔ P 78708729761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 162, value 2. -/
theorem cell14_meet : iter 162 8745414418 = iter 162 78708729761 := by
  decide +kernel
/-- Cell 16 at j = 463: u = 27811 + 463*131072 = 60714147, B = 34971348754, arrivals 143/143. -/
theorem cell16_arrivals :
    iter 143 34971348754 = 1 ∧ iter 143 314742138785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34971348754 ↔ P 314742138785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 73, value 2288. -/
theorem cell16_meet : iter 73 34971348754 = iter 73 314742138785 := by
  decide +kernel
/-- Cell 17 at j = 463: u = 224419 + 463*262144 = 121597091, B = 70039924498, arrivals 171/136. -/
theorem cell17_arrivals :
    iter 171 70039924498 = 1 ∧ iter 136 630359320481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70039924498 ↔ P 630359320481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 70039924498 ≠ iter k 630359320481 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 463: u = 93347 + 463*524288 = 242838691, B = 139875086098, arrivals 118/118. -/
theorem cell18_arrivals :
    iter 118 139875086098 = 1 ∧ iter 118 1258875774881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139875086098 ↔ P 1258875774881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 44, value 27723347. -/
theorem cell18_meet : iter 44 139875086098 = iter 44 1258875774881 := by
  decide +kernel
/-- Cell 28 at j = 463: u = 409824419 + 463*452984832 = 210141801635, B = 121041677741842, arrivals 204/204. -/
theorem cell28_arrivals :
    iter 204 121041677741842 = 1 ∧ iter 204 1089375099676577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121041677741842 ↔ P 1089375099676577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 63, value 900661493. -/
theorem cell28_meet : iter 63 121041677741842 = iter 63 1089375099676577 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 463: [4, 5, 9, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8545042 ≠ iter k 76905377 ∧
    iter k 17069842 ≠ iter k 153628577 ∧
    iter k 273477394 ≠ iter k 2461296545 ∧
    iter k 4371279634 ≠ iter k 39341516705 ∧
    iter k 70039924498 ≠ iter k 630359320481 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ463

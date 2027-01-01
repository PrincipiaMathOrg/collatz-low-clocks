set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3954.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3954, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3954 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3954.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3954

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










/-- Cell 0 at j = 3954: u = 0 + 3954*2 = 7908, B = 4555090, arrivals 57/230. -/
theorem cell0_arrivals :
    iter 57 4555090 = 1 ∧ iter 230 40995809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4555090 ↔ P 40995809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4555090 ≠ iter k 40995809 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3954: u = 1 + 3954*4 = 15817, B = 9110674, arrivals 90/139. -/
theorem cell1_arrivals :
    iter 90 9110674 = 1 ∧ iter 139 81996065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9110674 ↔ P 81996065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9110674 ≠ iter k 81996065 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3954: u = 7 + 3954*8 = 31639, B = 18224146, arrivals 91/159. -/
theorem cell2_arrivals :
    iter 91 18224146 = 1 ∧ iter 159 164017313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18224146 ↔ P 164017313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 18224146 = iter 158 164017313 := by
  decide +kernel
/-- Cell 3 at j = 3954: u = 11 + 3954*16 = 63275, B = 36446482, arrivals 149/144. -/
theorem cell3_arrivals :
    iter 149 36446482 = 1 ∧ iter 144 328018337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36446482 ↔ P 328018337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36446482 ≠ iter k 328018337 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3954: u = 19 + 3954*32 = 126547, B = 72891154, arrivals 142/104. -/
theorem cell4_arrivals :
    iter 142 72891154 = 1 ∧ iter 104 656020385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72891154 ↔ P 656020385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 141, value 2. -/
theorem cell4_meet : iter 141 72891154 = iter 141 656020385 := by
  decide +kernel
/-- Cell 5 at j = 3954: u = 3 + 3954*64 = 253059, B = 145762066, arrivals 143/235. -/
theorem cell5_arrivals :
    iter 143 145762066 = 1 ∧ iter 235 1311858593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145762066 ↔ P 1311858593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 234, value 2. -/
theorem cell5_meet : iter 234 145762066 = iter 234 1311858593 := by
  decide +kernel
/-- Cell 6 at j = 3954: u = 99 + 3954*128 = 506211, B = 291577618, arrivals 114/114. -/
theorem cell6_arrivals :
    iter 114 291577618 = 1 ∧ iter 114 2624198561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291577618 ↔ P 2624198561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 53, value 246854. -/
theorem cell6_meet : iter 53 291577618 = iter 53 2624198561 := by
  decide +kernel
/-- Cell 7 at j = 3954: u = 35 + 3954*256 = 1012259, B = 583061266, arrivals 80/80. -/
theorem cell7_arrivals :
    iter 80 583061266 = 1 ∧ iter 80 5247551393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583061266 ↔ P 5247551393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 43, value 693380. -/
theorem cell7_meet : iter 43 583061266 = iter 43 5247551393 := by
  decide +kernel
/-- Cell 8 at j = 3954: u = 419 + 3954*512 = 2024867, B = 1166323474, arrivals 238/238. -/
theorem cell8_arrivals :
    iter 238 1166323474 = 1 ∧ iter 238 10496911265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1166323474 ↔ P 10496911265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 197039324. -/
theorem cell8_meet : iter 20 1166323474 = iter 20 10496911265 := by
  decide +kernel
/-- Cell 9 at j = 3954: u = 675 + 3954*1024 = 4049571, B = 2332552978, arrivals 166/166. -/
theorem cell9_arrivals :
    iter 166 2332552978 = 1 ∧ iter 166 20992976801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2332552978 ↔ P 20992976801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 15585491. -/
theorem cell9_meet : iter 31 2332552978 = iter 31 20992976801 := by
  decide +kernel
/-- Cell 10 at j = 3954: u = 163 + 3954*2048 = 8097955, B = 4664422162, arrivals 148/148. -/
theorem cell10_arrivals :
    iter 148 4664422162 = 1 ∧ iter 148 41979799457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4664422162 ↔ P 41979799457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 78, value 6950. -/
theorem cell10_meet : iter 78 4664422162 = iter 78 41979799457 := by
  decide +kernel
/-- Cell 11 at j = 3954: u = 1187 + 3954*4096 = 16196771, B = 9329340178, arrivals 119/119. -/
theorem cell11_arrivals :
    iter 119 9329340178 = 1 ∧ iter 119 83964061601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9329340178 ↔ P 83964061601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 57, value 164549. -/
theorem cell11_meet : iter 57 9329340178 = iter 57 83964061601 := by
  decide +kernel
/-- Cell 12 at j = 3954: u = 7331 + 3954*8192 = 32398499, B = 18661535506, arrivals 101/139. -/
theorem cell12_arrivals :
    iter 101 18661535506 = 1 ∧ iter 139 167953819553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18661535506 ↔ P 167953819553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 138, value 2. -/
theorem cell12_meet : iter 138 18661535506 = iter 138 167953819553 := by
  decide +kernel
/-- Cell 13 at j = 3954: u = 3235 + 3954*16384 = 64785571, B = 37316488978, arrivals 151/151. -/
theorem cell13_arrivals :
    iter 151 37316488978 = 1 ∧ iter 151 335848400801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37316488978 ↔ P 335848400801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 2773559. -/
theorem cell13_meet : iter 47 37316488978 = iter 47 335848400801 := by
  decide +kernel
/-- Cell 14 at j = 3954: u = 11427 + 3954*32768 = 129576099, B = 74635833106, arrivals 103/114. -/
theorem cell14_arrivals :
    iter 103 74635833106 = 1 ∧ iter 114 671722497953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74635833106 ↔ P 671722497953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 74635833106 ≠ iter k 671722497953 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3954: u = 27811 + 3954*131072 = 518286499, B = 298533023506, arrivals 108/173. -/
theorem cell16_arrivals :
    iter 108 298533023506 = 1 ∧ iter 173 2686797211553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298533023506 ↔ P 2686797211553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 298533023506 ≠ iter k 2686797211553 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3954: u = 224419 + 3954*262144 = 1036741795, B = 597163274002, arrivals 117/117. -/
theorem cell17_arrivals :
    iter 117 597163274002 = 1 ∧ iter 117 5374469466017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597163274002 ↔ P 5374469466017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 83, value 250229. -/
theorem cell17_meet : iter 83 597163274002 = iter 83 5374469466017 := by
  decide +kernel
/-- Cell 18 at j = 3954: u = 93347 + 3954*524288 = 2073128099, B = 1194121785106, arrivals 248/286. -/
theorem cell18_arrivals :
    iter 248 1194121785106 = 1 ∧ iter 286 10747096065953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1194121785106 ↔ P 10747096065953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 285, value 2. -/
theorem cell18_meet : iter 285 1194121785106 = iter 285 10747096065953 := by
  decide +kernel
/-- Cell 28 at j = 3954: u = 409824419 + 3954*452984832 = 1791511850147, B = 1031910825684754, arrivals 150/150. -/
theorem cell28_arrivals :
    iter 150 1031910825684754 = 1 ∧ iter 150 9287197431162785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1031910825684754 ↔ P 9287197431162785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 56, value 36401144123. -/
theorem cell28_meet : iter 56 1031910825684754 = iter 56 9287197431162785 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3954: [0, 1, 3, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4555090 ≠ iter k 40995809 ∧
    iter k 9110674 ≠ iter k 81996065 ∧
    iter k 36446482 ≠ iter k 328018337 ∧
    iter k 74635833106 ≠ iter k 671722497953 ∧
    iter k 298533023506 ≠ iter k 2686797211553 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3954

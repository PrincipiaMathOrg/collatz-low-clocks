set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2569.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2569, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2569 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2569.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2569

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










/-- Cell 0 at j = 2569: u = 0 + 2569*2 = 5138, B = 2959570, arrivals 96/96. -/
theorem cell0_arrivals :
    iter 96 2959570 = 1 ∧ iter 96 26636129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2959570 ↔ P 26636129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 78, value 1073. -/
theorem cell0_meet : iter 78 2959570 = iter 78 26636129 := by
  decide +kernel
/-- Cell 1 at j = 2569: u = 1 + 2569*4 = 10277, B = 5919634, arrivals 97/186. -/
theorem cell1_arrivals :
    iter 97 5919634 = 1 ∧ iter 186 53276705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5919634 ↔ P 53276705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5919634 ≠ iter k 53276705 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2569: u = 7 + 2569*8 = 20559, B = 11842066, arrivals 160/114. -/
theorem cell2_arrivals :
    iter 160 11842066 = 1 ∧ iter 114 106578593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11842066 ↔ P 106578593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 159, value 2. -/
theorem cell2_meet : iter 159 11842066 = iter 159 106578593 := by
  decide +kernel
/-- Cell 3 at j = 2569: u = 11 + 2569*16 = 41115, B = 23682322, arrivals 115/85. -/
theorem cell3_arrivals :
    iter 115 23682322 = 1 ∧ iter 85 213140897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23682322 ↔ P 213140897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 114, value 2. -/
theorem cell3_meet : iter 114 23682322 = iter 114 213140897 := by
  decide +kernel
/-- Cell 4 at j = 2569: u = 19 + 2569*32 = 82227, B = 47362834, arrivals 189/105. -/
theorem cell4_arrivals :
    iter 189 47362834 = 1 ∧ iter 105 426265505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47362834 ↔ P 426265505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 188, value 2. -/
theorem cell4_meet : iter 188 47362834 = iter 188 426265505 := by
  decide +kernel
/-- Cell 5 at j = 2569: u = 3 + 2569*64 = 164419, B = 94705426, arrivals 101/101. -/
theorem cell5_arrivals :
    iter 101 94705426 = 1 ∧ iter 101 852348833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94705426 ↔ P 852348833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 15999587. -/
theorem cell5_meet : iter 20 94705426 = iter 20 852348833 := by
  decide +kernel
/-- Cell 6 at j = 2569: u = 99 + 2569*128 = 328931, B = 189464338, arrivals 118/118. -/
theorem cell6_arrivals :
    iter 118 189464338 = 1 ∧ iter 118 1705179041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189464338 ↔ P 1705179041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 89, value 911. -/
theorem cell6_meet : iter 89 189464338 = iter 89 1705179041 := by
  decide +kernel
/-- Cell 7 at j = 2569: u = 35 + 2569*256 = 657699, B = 378834706, arrivals 192/192. -/
theorem cell7_arrivals :
    iter 192 378834706 = 1 ∧ iter 192 3409512353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378834706 ↔ P 3409512353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 56889371. -/
theorem cell7_meet : iter 17 378834706 = iter 17 3409512353 := by
  decide +kernel
/-- Cell 8 at j = 2569: u = 419 + 2569*512 = 1315747, B = 757870354, arrivals 104/104. -/
theorem cell8_arrivals :
    iter 104 757870354 = 1 ∧ iter 104 6820833185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 757870354 ↔ P 6820833185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 42678344. -/
theorem cell8_meet : iter 20 757870354 = iter 20 6820833185 := by
  decide +kernel
/-- Cell 9 at j = 2569: u = 675 + 2569*1024 = 2631331, B = 1515646738, arrivals 91/91. -/
theorem cell9_arrivals :
    iter 91 1515646738 = 1 ∧ iter 91 13640820641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1515646738 ↔ P 13640820641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 42675698. -/
theorem cell9_meet : iter 21 1515646738 = iter 21 13640820641 := by
  decide +kernel
/-- Cell 10 at j = 2569: u = 163 + 2569*2048 = 5261475, B = 3030609682, arrivals 195/195. -/
theorem cell10_arrivals :
    iter 195 3030609682 = 1 ∧ iter 195 27275487137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3030609682 ↔ P 27275487137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 34, value 68342798. -/
theorem cell10_meet : iter 34 3030609682 = iter 34 27275487137 := by
  decide +kernel
/-- Cell 11 at j = 2569: u = 1187 + 2569*4096 = 10523811, B = 6061715218, arrivals 196/196. -/
theorem cell11_arrivals :
    iter 196 6061715218 = 1 ∧ iter 196 54555436961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6061715218 ↔ P 54555436961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 71, value 42815. -/
theorem cell11_meet : iter 71 6061715218 = iter 71 54555436961 := by
  decide +kernel
/-- Cell 12 at j = 2569: u = 7331 + 2569*8192 = 21052579, B = 12126285586, arrivals 170/113. -/
theorem cell12_arrivals :
    iter 170 12126285586 = 1 ∧ iter 113 109136570273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12126285586 ↔ P 109136570273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12126285586 ≠ iter k 109136570273 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2569: u = 3235 + 2569*16384 = 42093731, B = 24245989138, arrivals 198/217. -/
theorem cell13_arrivals :
    iter 198 24245989138 = 1 ∧ iter 217 218213902241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24245989138 ↔ P 218213902241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24245989138 ≠ iter k 218213902241 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2569: u = 11427 + 2569*32768 = 84192419, B = 48494833426, arrivals 145/218. -/
theorem cell14_arrivals :
    iter 145 48494833426 = 1 ∧ iter 218 436453500833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48494833426 ↔ P 436453500833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 48494833426 ≠ iter k 436453500833 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2569: u = 27811 + 2569*131072 = 336751779, B = 193969024786, arrivals 155/155. -/
theorem cell16_arrivals :
    iter 155 193969024786 = 1 ∧ iter 155 1745721223073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193969024786 ↔ P 1745721223073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 205038965. -/
theorem cell16_meet : iter 40 193969024786 = iter 40 1745721223073 := by
  decide +kernel
/-- Cell 17 at j = 2569: u = 224419 + 2569*262144 = 673672355, B = 388035276562, arrivals 148/164. -/
theorem cell17_arrivals :
    iter 148 388035276562 = 1 ∧ iter 164 3492317489057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388035276562 ↔ P 3492317489057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 163, value 2. -/
theorem cell17_meet : iter 163 388035276562 = iter 163 3492317489057 := by
  decide +kernel
/-- Cell 18 at j = 2569: u = 93347 + 2569*524288 = 1346989219, B = 775865790226, arrivals 203/130. -/
theorem cell18_arrivals :
    iter 203 775865790226 = 1 ∧ iter 130 6982792112033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 775865790226 ↔ P 6982792112033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 775865790226 ≠ iter k 6982792112033 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2569: u = 409824419 + 2569*452984832 = 1164127857827, B = 670537646108434, arrivals 246/219. -/
theorem cell28_arrivals :
    iter 246 670537646108434 = 1 ∧ iter 219 6034838814975905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 670537646108434 ↔ P 6034838814975905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 670537646108434 ≠ iter k 6034838814975905 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2569: [1, 12, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5919634 ≠ iter k 53276705 ∧
    iter k 12126285586 ≠ iter k 109136570273 ∧
    iter k 24245989138 ≠ iter k 218213902241 ∧
    iter k 48494833426 ≠ iter k 436453500833 ∧
    iter k 775865790226 ≠ iter k 6982792112033 ∧
    iter k 670537646108434 ≠ iter k 6034838814975905 :=
  ⟨cell1_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2569

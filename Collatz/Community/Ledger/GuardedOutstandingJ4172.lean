set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4172.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4172, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4172 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4172.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4172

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










/-- Cell 0 at j = 4172: u = 0 + 4172*2 = 8344, B = 4806226, arrivals 116/154. -/
theorem cell0_arrivals :
    iter 116 4806226 = 1 ∧ iter 154 43256033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4806226 ↔ P 43256033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 153, value 2. -/
theorem cell0_meet : iter 153 4806226 = iter 153 43256033 := by
  decide +kernel
/-- Cell 1 at j = 4172: u = 1 + 4172*4 = 16689, B = 9612946, arrivals 147/147. -/
theorem cell1_arrivals :
    iter 147 9612946 = 1 ∧ iter 147 86516513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9612946 ↔ P 86516513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 48, value 260435. -/
theorem cell1_meet : iter 48 9612946 = iter 48 86516513 := by
  decide +kernel
/-- Cell 2 at j = 4172: u = 7 + 4172*8 = 33383, B = 19228690, arrivals 83/129. -/
theorem cell2_arrivals :
    iter 83 19228690 = 1 ∧ iter 129 173058209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19228690 ↔ P 173058209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 128, value 2. -/
theorem cell2_meet : iter 128 19228690 = iter 128 173058209 := by
  decide +kernel
/-- Cell 3 at j = 4172: u = 11 + 4172*16 = 66763, B = 38455570, arrivals 157/184. -/
theorem cell3_arrivals :
    iter 157 38455570 = 1 ∧ iter 184 346100129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38455570 ↔ P 346100129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38455570 ≠ iter k 346100129 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4172: u = 19 + 4172*32 = 133523, B = 76909330, arrivals 69/120. -/
theorem cell4_arrivals :
    iter 69 76909330 = 1 ∧ iter 120 692183969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76909330 ↔ P 692183969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 76909330 ≠ iter k 692183969 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4172: u = 3 + 4172*64 = 267011, B = 153798418, arrivals 140/75. -/
theorem cell5_arrivals :
    iter 140 153798418 = 1 ∧ iter 75 1384185761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153798418 ↔ P 1384185761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 153798418 ≠ iter k 1384185761 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4172: u = 99 + 4172*128 = 534115, B = 307650322, arrivals 133/133. -/
theorem cell6_arrivals :
    iter 133 307650322 = 1 ∧ iter 133 2768852897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307650322 ↔ P 2768852897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 52, value 57881. -/
theorem cell6_meet : iter 52 307650322 = iter 52 2768852897 := by
  decide +kernel
/-- Cell 7 at j = 4172: u = 35 + 4172*256 = 1068067, B = 615206674, arrivals 77/77. -/
theorem cell7_arrivals :
    iter 77 615206674 = 1 ∧ iter 77 5536860065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615206674 ↔ P 5536860065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 61590134. -/
theorem cell7_meet : iter 16 615206674 = iter 16 5536860065 := by
  decide +kernel
/-- Cell 8 at j = 4172: u = 419 + 4172*512 = 2136483, B = 1230614290, arrivals 200/135. -/
theorem cell8_arrivals :
    iter 200 1230614290 = 1 ∧ iter 135 11075528609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1230614290 ↔ P 11075528609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1230614290 ≠ iter k 11075528609 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4172: u = 675 + 4172*1024 = 4272803, B = 2461134610, arrivals 201/136. -/
theorem cell9_arrivals :
    iter 201 2461134610 = 1 ∧ iter 136 22150211489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2461134610 ↔ P 22150211489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2461134610 ≠ iter k 22150211489 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4172: u = 163 + 4172*2048 = 8544419, B = 4921585426, arrivals 191/164. -/
theorem cell10_arrivals :
    iter 191 4921585426 = 1 ∧ iter 164 44294268833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4921585426 ↔ P 44294268833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4921585426 ≠ iter k 44294268833 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4172: u = 1187 + 4172*4096 = 17089699, B = 9843666706, arrivals 165/146. -/
theorem cell11_arrivals :
    iter 165 9843666706 = 1 ∧ iter 146 88593000353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9843666706 ↔ P 88593000353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9843666706 ≠ iter k 88593000353 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4172: u = 7331 + 4172*8192 = 34184355, B = 19690188562, arrivals 77/112. -/
theorem cell12_arrivals :
    iter 77 19690188562 = 1 ∧ iter 112 177211697057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19690188562 ↔ P 177211697057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19690188562 ≠ iter k 177211697057 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4172: u = 3235 + 4172*16384 = 68357283, B = 39373795090, arrivals 129/167. -/
theorem cell13_arrivals :
    iter 129 39373795090 = 1 ∧ iter 167 354364155809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39373795090 ↔ P 354364155809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 166, value 2. -/
theorem cell13_meet : iter 166 39373795090 = iter 166 354364155809 := by
  decide +kernel
/-- Cell 14 at j = 4172: u = 11427 + 4172*32768 = 136719523, B = 78750445330, arrivals 252/160. -/
theorem cell14_arrivals :
    iter 252 78750445330 = 1 ∧ iter 160 708754007969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78750445330 ↔ P 708754007969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 251, value 2. -/
theorem cell14_meet : iter 251 78750445330 = iter 251 708754007969 := by
  decide +kernel
/-- Cell 16 at j = 4172: u = 27811 + 4172*131072 = 546860195, B = 314991472402, arrivals 116/116. -/
theorem cell16_arrivals :
    iter 116 314991472402 = 1 ∧ iter 116 2834923251617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314991472402 ↔ P 2834923251617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 89, value 2063. -/
theorem cell16_meet : iter 89 314991472402 = iter 89 2834923251617 := by
  decide +kernel
/-- Cell 17 at j = 4172: u = 224419 + 4172*262144 = 1093889187, B = 630080171794, arrivals 144/339. -/
theorem cell17_arrivals :
    iter 144 630080171794 = 1 ∧ iter 339 5670721546145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 630080171794 ↔ P 5670721546145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 630080171794 ≠ iter k 5670721546145 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4172: u = 93347 + 4172*524288 = 2187422883, B = 1259955580690, arrivals 164/183. -/
theorem cell18_arrivals :
    iter 164 1259955580690 = 1 ∧ iter 183 11339600226209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1259955580690 ↔ P 11339600226209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1259955580690 ≠ iter k 11339600226209 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4172: u = 409824419 + 4172*452984832 = 1890262543523, B = 1088791225069330, arrivals 158/288. -/
theorem cell28_arrivals :
    iter 158 1088791225069330 = 1 ∧ iter 288 9799121025623969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1088791225069330 ↔ P 9799121025623969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 287, value 2. -/
theorem cell28_meet : iter 287 1088791225069330 = iter 287 9799121025623969 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 4172: [3, 4, 5, 8, 9, 10, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 38455570 ≠ iter k 346100129 ∧
    iter k 76909330 ≠ iter k 692183969 ∧
    iter k 153798418 ≠ iter k 1384185761 ∧
    iter k 1230614290 ≠ iter k 11075528609 ∧
    iter k 2461134610 ≠ iter k 22150211489 ∧
    iter k 4921585426 ≠ iter k 44294268833 ∧
    iter k 9843666706 ≠ iter k 88593000353 ∧
    iter k 19690188562 ≠ iter k 177211697057 ∧
    iter k 630080171794 ≠ iter k 5670721546145 ∧
    iter k 1259955580690 ≠ iter k 11339600226209 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4172

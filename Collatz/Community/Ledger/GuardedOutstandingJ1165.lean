set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1165.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1165, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1165 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1165.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1165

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










/-- Cell 0 at j = 1165: u = 0 + 1165*2 = 2330, B = 1342162, arrivals 122/160. -/
theorem cell0_arrivals :
    iter 122 1342162 = 1 ∧ iter 160 12079457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1342162 ↔ P 12079457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 1342162 = iter 159 12079457 := by
  decide +kernel
/-- Cell 1 at j = 1165: u = 1 + 1165*4 = 4661, B = 2684818, arrivals 69/337. -/
theorem cell1_arrivals :
    iter 69 2684818 = 1 ∧ iter 337 24163361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2684818 ↔ P 24163361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 336, value 2. -/
theorem cell1_meet : iter 336 2684818 = iter 336 24163361 := by
  decide +kernel
/-- Cell 2 at j = 1165: u = 7 + 1165*8 = 9327, B = 5372434, arrivals 143/143. -/
theorem cell2_arrivals :
    iter 143 5372434 = 1 ∧ iter 143 48351905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5372434 ↔ P 48351905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 34, value 40385. -/
theorem cell2_meet : iter 34 5372434 = iter 34 48351905 := by
  decide +kernel
/-- Cell 3 at j = 1165: u = 11 + 1165*16 = 18651, B = 10743058, arrivals 133/144. -/
theorem cell3_arrivals :
    iter 133 10743058 = 1 ∧ iter 144 96687521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10743058 ↔ P 96687521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10743058 ≠ iter k 96687521 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1165: u = 19 + 1165*32 = 37299, B = 21484306, arrivals 145/145. -/
theorem cell4_arrivals :
    iter 145 21484306 = 1 ∧ iter 145 193358753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21484306 ↔ P 193358753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 33, value 322994. -/
theorem cell4_meet : iter 33 21484306 = iter 33 193358753 := by
  decide +kernel
/-- Cell 5 at j = 1165: u = 3 + 1165*64 = 74563, B = 42948370, arrivals 119/146. -/
theorem cell5_arrivals :
    iter 119 42948370 = 1 ∧ iter 146 386535329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42948370 ↔ P 386535329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 42948370 ≠ iter k 386535329 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1165: u = 99 + 1165*128 = 149219, B = 85950226, arrivals 136/136. -/
theorem cell6_arrivals :
    iter 136 85950226 = 1 ∧ iter 136 773552033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85950226 ↔ P 773552033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 109, value 209. -/
theorem cell6_meet : iter 109 85950226 = iter 109 773552033 := by
  decide +kernel
/-- Cell 7 at j = 1165: u = 35 + 1165*256 = 298275, B = 171806482, arrivals 175/72. -/
theorem cell7_arrivals :
    iter 175 171806482 = 1 ∧ iter 72 1546258337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171806482 ↔ P 1546258337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 171806482 ≠ iter k 1546258337 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1165: u = 419 + 1165*512 = 596899, B = 343813906, arrivals 149/138. -/
theorem cell8_arrivals :
    iter 149 343813906 = 1 ∧ iter 138 3094325153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343813906 ↔ P 3094325153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 343813906 ≠ iter k 3094325153 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1165: u = 675 + 1165*1024 = 1193635, B = 687533842, arrivals 123/123. -/
theorem cell9_arrivals :
    iter 123 687533842 = 1 ∧ iter 123 6187804577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 687533842 ↔ P 6187804577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 81, value 31115. -/
theorem cell9_meet : iter 81 687533842 = iter 81 6187804577 := by
  decide +kernel
/-- Cell 10 at j = 1165: u = 163 + 1165*2048 = 2386083, B = 1374383890, arrivals 197/151. -/
theorem cell10_arrivals :
    iter 197 1374383890 = 1 ∧ iter 151 12369455009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1374383890 ↔ P 12369455009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 196, value 2. -/
theorem cell10_meet : iter 196 1374383890 = iter 196 12369455009 := by
  decide +kernel
/-- Cell 11 at j = 1165: u = 1187 + 1165*4096 = 4773027, B = 2749263634, arrivals 141/152. -/
theorem cell11_arrivals :
    iter 141 2749263634 = 1 ∧ iter 152 24743372705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2749263634 ↔ P 24743372705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2749263634 ≠ iter k 24743372705 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1165: u = 7331 + 1165*8192 = 9551011, B = 5501382418, arrivals 218/218. -/
theorem cell12_arrivals :
    iter 218 5501382418 = 1 ∧ iter 218 49512441761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5501382418 ↔ P 49512441761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 147, value 1520. -/
theorem cell12_meet : iter 147 5501382418 = iter 147 49512441761 := by
  decide +kernel
/-- Cell 13 at j = 1165: u = 3235 + 1165*16384 = 19090595, B = 10996182802, arrivals 154/181. -/
theorem cell13_arrivals :
    iter 154 10996182802 = 1 ∧ iter 181 98965645217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10996182802 ↔ P 98965645217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10996182802 ≠ iter k 98965645217 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1165: u = 11427 + 1165*32768 = 38186147, B = 21995220754, arrivals 163/117. -/
theorem cell14_arrivals :
    iter 163 21995220754 = 1 ∧ iter 117 197956986785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21995220754 ↔ P 197956986785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 162, value 2. -/
theorem cell14_meet : iter 162 21995220754 = iter 162 197956986785 := by
  decide +kernel
/-- Cell 16 at j = 1165: u = 27811 + 1165*131072 = 152726691, B = 87970574098, arrivals 95/184. -/
theorem cell16_arrivals :
    iter 95 87970574098 = 1 ∧ iter 184 791735166881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87970574098 ↔ P 791735166881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 87970574098 ≠ iter k 791735166881 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1165: u = 224419 + 1165*262144 = 305622179, B = 176038375186, arrivals 85/166. -/
theorem cell17_arrivals :
    iter 85 176038375186 = 1 ∧ iter 166 1584345376673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176038375186 ↔ P 1584345376673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 176038375186 ≠ iter k 1584345376673 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1165: u = 93347 + 1165*524288 = 610888867, B = 351871987474, arrivals 159/205. -/
theorem cell18_arrivals :
    iter 159 351871987474 = 1 ∧ iter 205 3166847887265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351871987474 ↔ P 3166847887265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 204, value 2. -/
theorem cell18_meet : iter 204 351871987474 = iter 204 3166847887265 := by
  decide +kernel
/-- Cell 28 at j = 1165: u = 409824419 + 1165*452984832 = 528137153699, B = 304207000530706, arrivals 126/191. -/
theorem cell28_arrivals :
    iter 126 304207000530706 = 1 ∧ iter 191 2737863004776353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304207000530706 ↔ P 2737863004776353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 304207000530706 ≠ iter k 2737863004776353 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1165: [3, 5, 7, 8, 11, 13, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10743058 ≠ iter k 96687521 ∧
    iter k 42948370 ≠ iter k 386535329 ∧
    iter k 171806482 ≠ iter k 1546258337 ∧
    iter k 343813906 ≠ iter k 3094325153 ∧
    iter k 2749263634 ≠ iter k 24743372705 ∧
    iter k 10996182802 ≠ iter k 98965645217 ∧
    iter k 87970574098 ≠ iter k 791735166881 ∧
    iter k 176038375186 ≠ iter k 1584345376673 ∧
    iter k 304207000530706 ≠ iter k 2737863004776353 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1165

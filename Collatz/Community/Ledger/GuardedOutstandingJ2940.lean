set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2940.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2940, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2940 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2940.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2940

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










/-- Cell 0 at j = 2940: u = 0 + 2940*2 = 5880, B = 3386962, arrivals 163/136. -/
theorem cell0_arrivals :
    iter 163 3386962 = 1 ∧ iter 136 30482657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3386962 ↔ P 30482657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3386962 ≠ iter k 30482657 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2940: u = 1 + 2940*4 = 11761, B = 6774418, arrivals 88/126. -/
theorem cell1_arrivals :
    iter 88 6774418 = 1 ∧ iter 126 60969761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6774418 ↔ P 60969761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 125, value 2. -/
theorem cell1_meet : iter 125 6774418 = iter 125 60969761 := by
  decide +kernel
/-- Cell 2 at j = 2940: u = 7 + 2940*8 = 23527, B = 13551634, arrivals 165/165. -/
theorem cell2_arrivals :
    iter 165 13551634 = 1 ∧ iter 165 121964705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13551634 ↔ P 121964705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 38, value 171902. -/
theorem cell2_meet : iter 38 13551634 = iter 38 121964705 := by
  decide +kernel
/-- Cell 3 at j = 2940: u = 11 + 2940*16 = 47051, B = 27101458, arrivals 158/128. -/
theorem cell3_arrivals :
    iter 158 27101458 = 1 ∧ iter 128 243913121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27101458 ↔ P 243913121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 157, value 2. -/
theorem cell3_meet : iter 157 27101458 = iter 157 243913121 := by
  decide +kernel
/-- Cell 4 at j = 2940: u = 19 + 2940*32 = 94099, B = 54201106, arrivals 110/148. -/
theorem cell4_arrivals :
    iter 110 54201106 = 1 ∧ iter 148 487809953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54201106 ↔ P 487809953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 54201106 = iter 147 487809953 := by
  decide +kernel
/-- Cell 5 at j = 2940: u = 3 + 2940*64 = 188163, B = 108381970, arrivals 198/141. -/
theorem cell5_arrivals :
    iter 198 108381970 = 1 ∧ iter 141 975437729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108381970 ↔ P 975437729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 108381970 ≠ iter k 975437729 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2940: u = 99 + 2940*128 = 376419, B = 216817426, arrivals 85/161. -/
theorem cell6_arrivals :
    iter 85 216817426 = 1 ∧ iter 161 1951356833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216817426 ↔ P 1951356833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 160, value 2. -/
theorem cell6_meet : iter 160 216817426 = iter 160 1951356833 := by
  decide +kernel
/-- Cell 7 at j = 2940: u = 35 + 2940*256 = 752675, B = 433540882, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 433540882 = 1 ∧ iter 143 3901867937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433540882 ↔ P 3901867937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 43403042. -/
theorem cell7_meet : iter 16 433540882 = iter 16 3901867937 := by
  decide +kernel
/-- Cell 8 at j = 2940: u = 419 + 2940*512 = 1505699, B = 867282706, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 867282706 = 1 ∧ iter 133 7805544353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 867282706 ↔ P 7805544353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 15453200. -/
theorem cell8_meet : iter 28 867282706 = iter 28 7805544353 := by
  decide +kernel
/-- Cell 9 at j = 2940: u = 675 + 2940*1024 = 3011235, B = 1734471442, arrivals 172/164. -/
theorem cell9_arrivals :
    iter 172 1734471442 = 1 ∧ iter 164 15610242977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1734471442 ↔ P 15610242977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 171, value 2. -/
theorem cell9_meet : iter 171 1734471442 = iter 171 15610242977 := by
  decide +kernel
/-- Cell 10 at j = 2940: u = 163 + 2940*2048 = 6021283, B = 3468259090, arrivals 173/154. -/
theorem cell10_arrivals :
    iter 173 3468259090 = 1 ∧ iter 154 31214331809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3468259090 ↔ P 31214331809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3468259090 ≠ iter k 31214331809 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2940: u = 1187 + 2940*4096 = 12043427, B = 6937014034, arrivals 174/174. -/
theorem cell11_arrivals :
    iter 174 6937014034 = 1 ∧ iter 174 62433126305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6937014034 ↔ P 62433126305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 82402238. -/
theorem cell11_meet : iter 27 6937014034 = iter 27 62433126305 := by
  decide +kernel
/-- Cell 12 at j = 2940: u = 7331 + 2940*8192 = 24091811, B = 13876883218, arrivals 175/175. -/
theorem cell12_arrivals :
    iter 175 13876883218 = 1 ∧ iter 175 124891948961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13876883218 ↔ P 124891948961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 88, value 4907. -/
theorem cell12_meet : iter 88 13876883218 = iter 88 124891948961 := by
  decide +kernel
/-- Cell 13 at j = 2940: u = 3235 + 2940*16384 = 48172195, B = 27747184402, arrivals 168/241. -/
theorem cell13_arrivals :
    iter 168 27747184402 = 1 ∧ iter 241 249724659617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27747184402 ↔ P 249724659617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27747184402 ≠ iter k 249724659617 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2940: u = 11427 + 2940*32768 = 96349347, B = 55497223954, arrivals 150/169. -/
theorem cell14_arrivals :
    iter 150 55497223954 = 1 ∧ iter 169 499475015585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55497223954 ↔ P 499475015585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 55497223954 ≠ iter k 499475015585 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2940: u = 27811 + 2940*131072 = 385379491, B = 221978586898, arrivals 179/179. -/
theorem cell16_arrivals :
    iter 179 221978586898 = 1 ∧ iter 179 1997807282081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221978586898 ↔ P 1997807282081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 1668601235. -/
theorem cell16_meet : iter 34 221978586898 = iter 34 1997807282081 := by
  decide +kernel
/-- Cell 17 at j = 2940: u = 224419 + 2940*262144 = 770927779, B = 444054400786, arrivals 188/264. -/
theorem cell17_arrivals :
    iter 188 444054400786 = 1 ∧ iter 264 3996489607073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444054400786 ↔ P 3996489607073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 263, value 2. -/
theorem cell17_meet : iter 263 444054400786 = iter 263 3996489607073 := by
  decide +kernel
/-- Cell 18 at j = 2940: u = 93347 + 2940*524288 = 1541500067, B = 887904038674, arrivals 284/284. -/
theorem cell18_arrivals :
    iter 284 887904038674 = 1 ∧ iter 284 7991136348065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 887904038674 ↔ P 7991136348065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 94, value 397307. -/
theorem cell18_meet : iter 94 887904038674 = iter 94 7991136348065 := by
  decide +kernel
/-- Cell 28 at j = 2940: u = 409824419 + 2940*452984832 = 1332185230499, B = 767338692767506, arrivals 216/335. -/
theorem cell28_arrivals :
    iter 216 767338692767506 = 1 ∧ iter 335 6906048234907553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 767338692767506 ↔ P 6906048234907553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 767338692767506 ≠ iter k 6906048234907553 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2940: [0, 5, 10, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3386962 ≠ iter k 30482657 ∧
    iter k 108381970 ≠ iter k 975437729 ∧
    iter k 3468259090 ≠ iter k 31214331809 ∧
    iter k 27747184402 ≠ iter k 249724659617 ∧
    iter k 55497223954 ≠ iter k 499475015585 ∧
    iter k 767338692767506 ≠ iter k 6906048234907553 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2940

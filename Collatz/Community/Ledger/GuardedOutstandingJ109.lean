set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 109.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 109, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 109 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 109.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ109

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










/-- Cell 0 at j = 109: u = 0 + 109*2 = 218, B = 125650, arrivals 60/90. -/
theorem cell0_arrivals :
    iter 60 125650 = 1 ∧ iter 90 1130849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125650 ↔ P 1130849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 89, value 2. -/
theorem cell0_meet : iter 89 125650 = iter 89 1130849 := by
  decide +kernel
/-- Cell 1 at j = 109: u = 1 + 109*4 = 437, B = 251794, arrivals 61/118. -/
theorem cell1_arrivals :
    iter 61 251794 = 1 ∧ iter 118 2266145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251794 ↔ P 2266145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 251794 ≠ iter k 2266145 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 109: u = 7 + 109*8 = 879, B = 506386, arrivals 100/119. -/
theorem cell2_arrivals :
    iter 100 506386 = 1 ∧ iter 119 4557473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506386 ↔ P 4557473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 506386 ≠ iter k 4557473 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 109: u = 11 + 109*16 = 1755, B = 1010962, arrivals 166/166. -/
theorem cell3_arrivals :
    iter 166 1010962 = 1 ∧ iter 166 9098657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1010962 ↔ P 9098657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 243182. -/
theorem cell3_meet : iter 29 1010962 = iter 29 9098657 := by
  decide +kernel
/-- Cell 4 at j = 109: u = 19 + 109*32 = 3507, B = 2020114, arrivals 75/148. -/
theorem cell4_arrivals :
    iter 75 2020114 = 1 ∧ iter 148 18181025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2020114 ↔ P 18181025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 2020114 ≠ iter k 18181025 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 109: u = 3 + 109*64 = 6979, B = 4019986, arrivals 149/103. -/
theorem cell5_arrivals :
    iter 149 4019986 = 1 ∧ iter 103 36179873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4019986 ↔ P 36179873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 148, value 2. -/
theorem cell5_meet : iter 148 4019986 = iter 148 36179873 := by
  decide +kernel
/-- Cell 6 at j = 109: u = 99 + 109*128 = 14051, B = 8093458, arrivals 93/77. -/
theorem cell6_arrivals :
    iter 93 8093458 = 1 ∧ iter 77 72841121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8093458 ↔ P 72841121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 92, value 2. -/
theorem cell6_meet : iter 92 8093458 = iter 92 72841121 := by
  decide +kernel
/-- Cell 7 at j = 109: u = 35 + 109*256 = 27939, B = 16092946, arrivals 151/67. -/
theorem cell7_arrivals :
    iter 151 16092946 = 1 ∧ iter 67 144836513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16092946 ↔ P 144836513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 150, value 2. -/
theorem cell7_meet : iter 150 16092946 = iter 150 144836513 := by
  decide +kernel
/-- Cell 8 at j = 109: u = 419 + 109*512 = 56227, B = 32386834, arrivals 144/114. -/
theorem cell8_arrivals :
    iter 144 32386834 = 1 ∧ iter 114 291481505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32386834 ↔ P 291481505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 143, value 2. -/
theorem cell8_meet : iter 143 32386834 = iter 143 291481505 := by
  decide +kernel
/-- Cell 9 at j = 109: u = 675 + 109*1024 = 112291, B = 64679698, arrivals 145/88. -/
theorem cell9_arrivals :
    iter 145 64679698 = 1 ∧ iter 88 582117281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64679698 ↔ P 582117281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 64679698 ≠ iter k 582117281 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 109: u = 163 + 109*2048 = 223395, B = 128675602, arrivals 100/165. -/
theorem cell10_arrivals :
    iter 100 128675602 = 1 ∧ iter 165 1158080417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128675602 ↔ P 1158080417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 128675602 ≠ iter k 1158080417 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 109: u = 1187 + 109*4096 = 447651, B = 257847058, arrivals 174/147. -/
theorem cell11_arrivals :
    iter 174 257847058 = 1 ∧ iter 147 2320623521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257847058 ↔ P 2320623521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 257847058 ≠ iter k 2320623521 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 109: u = 7331 + 109*8192 = 900259, B = 518549266, arrivals 175/175. -/
theorem cell12_arrivals :
    iter 175 518549266 = 1 ∧ iter 175 4666943393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518549266 ↔ P 4666943393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 83, value 52802. -/
theorem cell12_meet : iter 83 518549266 = iter 83 4666943393 := by
  decide +kernel
/-- Cell 13 at j = 109: u = 3235 + 109*16384 = 1789091, B = 1030516498, arrivals 149/149. -/
theorem cell13_arrivals :
    iter 149 1030516498 = 1 ∧ iter 149 9274648481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1030516498 ↔ P 9274648481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 54, value 16157. -/
theorem cell13_meet : iter 54 1030516498 = iter 54 9274648481 := by
  decide +kernel
/-- Cell 14 at j = 109: u = 11427 + 109*32768 = 3583139, B = 2063888146, arrivals 261/104. -/
theorem cell14_arrivals :
    iter 261 2063888146 = 1 ∧ iter 104 18574993313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2063888146 ↔ P 18574993313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 2063888146 ≠ iter k 18574993313 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 109: u = 27811 + 109*131072 = 14314659, B = 8245243666, arrivals 187/187. -/
theorem cell16_arrivals :
    iter 187 8245243666 = 1 ∧ iter 187 74207192993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8245243666 ↔ P 74207192993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 45, value 2451323. -/
theorem cell16_meet : iter 45 8245243666 = iter 45 74207192993 := by
  decide +kernel
/-- Cell 17 at j = 109: u = 224419 + 109*262144 = 28798115, B = 16587714322, arrivals 115/145. -/
theorem cell17_arrivals :
    iter 115 16587714322 = 1 ∧ iter 145 149289428897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16587714322 ↔ P 149289428897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 144, value 2. -/
theorem cell17_meet : iter 144 16587714322 = iter 144 149289428897 := by
  decide +kernel
/-- Cell 18 at j = 109: u = 93347 + 109*524288 = 57240739, B = 32970665746, arrivals 219/219. -/
theorem cell18_arrivals :
    iter 219 32970665746 = 1 ∧ iter 219 296735991713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32970665746 ↔ P 296735991713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 141, value 21584. -/
theorem cell18_meet : iter 141 32970665746 = iter 141 296735991713 := by
  decide +kernel
/-- Cell 28 at j = 109: u = 409824419 + 109*452984832 = 49785171107, B = 28676258557714, arrivals 194/110. -/
theorem cell28_arrivals :
    iter 194 28676258557714 = 1 ∧ iter 110 258086327019425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28676258557714 ↔ P 258086327019425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 193, value 2. -/
theorem cell28_meet : iter 193 28676258557714 = iter 193 258086327019425 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 109: [1, 2, 4, 9, 10, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 251794 ≠ iter k 2266145 ∧
    iter k 506386 ≠ iter k 4557473 ∧
    iter k 2020114 ≠ iter k 18181025 ∧
    iter k 64679698 ≠ iter k 582117281 ∧
    iter k 128675602 ≠ iter k 1158080417 ∧
    iter k 257847058 ≠ iter k 2320623521 ∧
    iter k 2063888146 ≠ iter k 18574993313 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ109

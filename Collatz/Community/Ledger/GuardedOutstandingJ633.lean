set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 633.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 633, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 633 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 633.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ633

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










/-- Cell 0 at j = 633: u = 0 + 633*2 = 1266, B = 729298, arrivals 118/110. -/
theorem cell0_arrivals :
    iter 118 729298 = 1 ∧ iter 110 6563681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 729298 ↔ P 6563681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 117, value 2. -/
theorem cell0_meet : iter 117 729298 = iter 117 6563681 := by
  decide +kernel
/-- Cell 1 at j = 633: u = 1 + 633*4 = 2533, B = 1459090, arrivals 92/138. -/
theorem cell1_arrivals :
    iter 92 1459090 = 1 ∧ iter 138 13131809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1459090 ↔ P 13131809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 137, value 2. -/
theorem cell1_meet : iter 137 1459090 = iter 137 13131809 := by
  decide +kernel
/-- Cell 2 at j = 633: u = 7 + 633*8 = 5071, B = 2920978, arrivals 47/131. -/
theorem cell2_arrivals :
    iter 47 2920978 = 1 ∧ iter 131 26288801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2920978 ↔ P 26288801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 130, value 2. -/
theorem cell2_meet : iter 130 2920978 = iter 130 26288801 := by
  decide +kernel
/-- Cell 3 at j = 633: u = 11 + 633*16 = 10139, B = 5840146, arrivals 132/151. -/
theorem cell3_arrivals :
    iter 132 5840146 = 1 ∧ iter 151 52561313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5840146 ↔ P 52561313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5840146 ≠ iter k 52561313 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 633: u = 19 + 633*32 = 20275, B = 11678482, arrivals 217/217. -/
theorem cell4_arrivals :
    iter 217 11678482 = 1 ∧ iter 217 105106337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11678482 ↔ P 105106337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 28, value 5618342. -/
theorem cell4_meet : iter 28 11678482 = iter 28 105106337 := by
  decide +kernel
/-- Cell 5 at j = 633: u = 3 + 633*64 = 40515, B = 23336722, arrivals 161/123. -/
theorem cell5_arrivals :
    iter 161 23336722 = 1 ∧ iter 123 210030497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23336722 ↔ P 210030497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 160, value 2. -/
theorem cell5_meet : iter 160 23336722 = iter 160 210030497 := by
  decide +kernel
/-- Cell 6 at j = 633: u = 99 + 633*128 = 81123, B = 46726930, arrivals 135/135. -/
theorem cell6_arrivals :
    iter 135 46726930 = 1 ∧ iter 135 420542369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46726930 ↔ P 420542369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 5262716. -/
theorem cell6_meet : iter 19 46726930 = iter 19 420542369 := by
  decide +kernel
/-- Cell 7 at j = 633: u = 35 + 633*256 = 162083, B = 93359890, arrivals 68/68. -/
theorem cell7_arrivals :
    iter 68 93359890 = 1 ∧ iter 68 840239009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93359890 ↔ P 840239009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 14019797. -/
theorem cell7_meet : iter 17 93359890 = iter 17 840239009 := by
  decide +kernel
/-- Cell 8 at j = 633: u = 419 + 633*512 = 324515, B = 186920722, arrivals 121/126. -/
theorem cell8_arrivals :
    iter 121 186920722 = 1 ∧ iter 126 1682286497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186920722 ↔ P 1682286497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 186920722 ≠ iter k 1682286497 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 633: u = 675 + 633*1024 = 648867, B = 373747474, arrivals 146/146. -/
theorem cell9_arrivals :
    iter 146 373747474 = 1 ∧ iter 146 3363727265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373747474 ↔ P 3363727265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 39, value 7111397. -/
theorem cell9_meet : iter 39 373747474 = iter 39 3363727265 := by
  decide +kernel
/-- Cell 10 at j = 633: u = 163 + 633*2048 = 1296547, B = 746811154, arrivals 166/193. -/
theorem cell10_arrivals :
    iter 166 746811154 = 1 ∧ iter 193 6721300385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 746811154 ↔ P 6721300385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 746811154 ≠ iter k 6721300385 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 633: u = 1187 + 633*4096 = 2593955, B = 1494118162, arrivals 213/213. -/
theorem cell11_arrivals :
    iter 213 1494118162 = 1 ∧ iter 213 13447063457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1494118162 ↔ P 13447063457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 23664107. -/
theorem cell11_meet : iter 25 1494118162 = iter 25 13447063457 := by
  decide +kernel
/-- Cell 12 at j = 633: u = 7331 + 633*8192 = 5192867, B = 2991091474, arrivals 130/141. -/
theorem cell12_arrivals :
    iter 130 2991091474 = 1 ∧ iter 141 26919823265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2991091474 ↔ P 26919823265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2991091474 ≠ iter k 26919823265 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 633: u = 3235 + 633*16384 = 10374307, B = 5975600914, arrivals 169/142. -/
theorem cell13_arrivals :
    iter 169 5975600914 = 1 ∧ iter 142 53780408225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5975600914 ↔ P 53780408225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5975600914 ≠ iter k 53780408225 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 633: u = 11427 + 633*32768 = 20753571, B = 11954056978, arrivals 159/235. -/
theorem cell14_arrivals :
    iter 159 11954056978 = 1 ∧ iter 235 107586512801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11954056978 ↔ P 107586512801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 234, value 2. -/
theorem cell14_meet : iter 234 11954056978 = iter 234 107586512801 := by
  decide +kernel
/-- Cell 16 at j = 633: u = 27811 + 633*131072 = 82996387, B = 47805918994, arrivals 129/129. -/
theorem cell16_arrivals :
    iter 129 47805918994 = 1 ∧ iter 129 430253270945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47805918994 ↔ P 430253270945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 35491808. -/
theorem cell16_meet : iter 31 47805918994 = iter 31 430253270945 := by
  decide +kernel
/-- Cell 17 at j = 633: u = 224419 + 633*262144 = 166161571, B = 95709064978, arrivals 130/146. -/
theorem cell17_arrivals :
    iter 130 95709064978 = 1 ∧ iter 146 861381584801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95709064978 ↔ P 861381584801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 145, value 2. -/
theorem cell17_meet : iter 145 95709064978 = iter 145 861381584801 := by
  decide +kernel
/-- Cell 18 at j = 633: u = 93347 + 633*524288 = 331967651, B = 191213367058, arrivals 117/131. -/
theorem cell18_arrivals :
    iter 117 191213367058 = 1 ∧ iter 131 1720920303521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191213367058 ↔ P 1720920303521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 130, value 2. -/
theorem cell18_meet : iter 130 191213367058 = iter 130 1720920303521 := by
  decide +kernel
/-- Cell 28 at j = 633: u = 409824419 + 633*452984832 = 287149223075, B = 165397952491282, arrivals 152/190. -/
theorem cell28_arrivals :
    iter 152 165397952491282 = 1 ∧ iter 190 1488581572421537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165397952491282 ↔ P 1488581572421537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 189, value 2. -/
theorem cell28_meet : iter 189 165397952491282 = iter 189 1488581572421537 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 633: [3, 8, 10, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5840146 ≠ iter k 52561313 ∧
    iter k 186920722 ≠ iter k 1682286497 ∧
    iter k 746811154 ≠ iter k 6721300385 ∧
    iter k 2991091474 ≠ iter k 26919823265 ∧
    iter k 5975600914 ≠ iter k 53780408225 :=
  ⟨cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ633

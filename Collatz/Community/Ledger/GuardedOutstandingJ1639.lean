set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1639.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1639, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1639 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1639.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1639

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










/-- Cell 0 at j = 1639: u = 0 + 1639*2 = 3278, B = 1888210, arrivals 178/75. -/
theorem cell0_arrivals :
    iter 178 1888210 = 1 ∧ iter 75 16993889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1888210 ↔ P 16993889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1888210 ≠ iter k 16993889 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1639: u = 1 + 1639*4 = 6557, B = 3776914, arrivals 103/160. -/
theorem cell1_arrivals :
    iter 103 3776914 = 1 ∧ iter 160 33992225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3776914 ↔ P 33992225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3776914 ≠ iter k 33992225 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1639: u = 7 + 1639*8 = 13119, B = 7556626, arrivals 142/104. -/
theorem cell2_arrivals :
    iter 142 7556626 = 1 ∧ iter 104 68009633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7556626 ↔ P 68009633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 141, value 2. -/
theorem cell2_meet : iter 141 7556626 = iter 141 68009633 := by
  decide +kernel
/-- Cell 3 at j = 1639: u = 11 + 1639*16 = 26235, B = 15111442, arrivals 105/124. -/
theorem cell3_arrivals :
    iter 105 15111442 = 1 ∧ iter 124 136002977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15111442 ↔ P 136002977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15111442 ≠ iter k 136002977 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1639: u = 19 + 1639*32 = 52467, B = 30221074, arrivals 125/125. -/
theorem cell4_arrivals :
    iter 125 30221074 = 1 ∧ iter 125 271989665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30221074 ↔ P 271989665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 46, value 121295. -/
theorem cell4_meet : iter 46 30221074 = iter 46 271989665 := by
  decide +kernel
/-- Cell 5 at j = 1639: u = 3 + 1639*64 = 104899, B = 60421906, arrivals 156/183. -/
theorem cell5_arrivals :
    iter 156 60421906 = 1 ∧ iter 183 543797153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60421906 ↔ P 543797153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 60421906 ≠ iter k 543797153 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1639: u = 99 + 1639*128 = 209891, B = 120897298, arrivals 244/108. -/
theorem cell6_arrivals :
    iter 244 120897298 = 1 ∧ iter 108 1088075681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120897298 ↔ P 1088075681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 243, value 2. -/
theorem cell6_meet : iter 243 120897298 = iter 243 1088075681 := by
  decide +kernel
/-- Cell 7 at j = 1639: u = 35 + 1639*256 = 419619, B = 241700626, arrivals 139/166. -/
theorem cell7_arrivals :
    iter 139 241700626 = 1 ∧ iter 166 2175305633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241700626 ↔ P 2175305633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 241700626 ≠ iter k 2175305633 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1639: u = 419 + 1639*512 = 839587, B = 483602194, arrivals 140/102. -/
theorem cell8_arrivals :
    iter 140 483602194 = 1 ∧ iter 102 4352419745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483602194 ↔ P 4352419745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 139, value 2. -/
theorem cell8_meet : iter 139 483602194 = iter 139 4352419745 := by
  decide +kernel
/-- Cell 9 at j = 1639: u = 675 + 1639*1024 = 1679011, B = 967110418, arrivals 168/168. -/
theorem cell9_arrivals :
    iter 168 967110418 = 1 ∧ iter 168 8703993761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 967110418 ↔ P 8703993761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 62, value 4799. -/
theorem cell9_meet : iter 62 967110418 = iter 62 8703993761 := by
  decide +kernel
/-- Cell 10 at j = 1639: u = 163 + 1639*2048 = 3356835, B = 1933537042, arrivals 85/169. -/
theorem cell10_arrivals :
    iter 85 1933537042 = 1 ∧ iter 169 17401833377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1933537042 ↔ P 17401833377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 168, value 2. -/
theorem cell10_meet : iter 168 1933537042 = iter 168 17401833377 := by
  decide +kernel
/-- Cell 11 at j = 1639: u = 1187 + 1639*4096 = 6714531, B = 3867569938, arrivals 143/151. -/
theorem cell11_arrivals :
    iter 143 3867569938 = 1 ∧ iter 151 34808129441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3867569938 ↔ P 34808129441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 150, value 2. -/
theorem cell11_meet : iter 150 3867569938 = iter 150 34808129441 := by
  decide +kernel
/-- Cell 12 at j = 1639: u = 7331 + 1639*8192 = 13434019, B = 7737995026, arrivals 228/106. -/
theorem cell12_arrivals :
    iter 228 7737995026 = 1 ∧ iter 106 69641955233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7737995026 ↔ P 69641955233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 227, value 2. -/
theorem cell12_meet : iter 227 7737995026 = iter 227 69641955233 := by
  decide +kernel
/-- Cell 13 at j = 1639: u = 3235 + 1639*16384 = 26856611, B = 15469408018, arrivals 153/153. -/
theorem cell13_arrivals :
    iter 153 15469408018 = 1 ∧ iter 153 139224672161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15469408018 ↔ P 139224672161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 57, value 272846. -/
theorem cell13_meet : iter 57 15469408018 = iter 57 139224672161 := by
  decide +kernel
/-- Cell 14 at j = 1639: u = 11427 + 1639*32768 = 53718179, B = 30941671186, arrivals 238/230. -/
theorem cell14_arrivals :
    iter 238 30941671186 = 1 ∧ iter 230 278475040673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30941671186 ↔ P 278475040673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 237, value 2. -/
theorem cell14_meet : iter 237 30941671186 = iter 237 278475040673 := by
  decide +kernel
/-- Cell 16 at j = 1639: u = 27811 + 1639*131072 = 214854819, B = 123756375826, arrivals 148/175. -/
theorem cell16_arrivals :
    iter 148 123756375826 = 1 ∧ iter 175 1113807382433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123756375826 ↔ P 1113807382433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 123756375826 ≠ iter k 1113807382433 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1639: u = 224419 + 1639*262144 = 429878435, B = 247609978642, arrivals 119/241. -/
theorem cell17_arrivals :
    iter 119 247609978642 = 1 ∧ iter 241 2228489807777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247609978642 ↔ P 2228489807777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 240, value 2. -/
theorem cell17_meet : iter 240 247609978642 = iter 240 2228489807777 := by
  decide +kernel
/-- Cell 18 at j = 1639: u = 93347 + 1639*524288 = 859401379, B = 495015194386, arrivals 177/188. -/
theorem cell18_arrivals :
    iter 177 495015194386 = 1 ∧ iter 188 4455136749473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495015194386 ↔ P 4455136749473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 495015194386 ≠ iter k 4455136749473 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1639: u = 409824419 + 1639*452984832 = 742851964067, B = 427882731302674, arrivals 163/163. -/
theorem cell28_arrivals :
    iter 163 427882731302674 = 1 ∧ iter 163 3850944581724065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427882731302674 ↔ P 3850944581724065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 78, value 7870214. -/
theorem cell28_meet : iter 78 427882731302674 = iter 78 3850944581724065 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1639: [0, 1, 3, 5, 7, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1888210 ≠ iter k 16993889 ∧
    iter k 3776914 ≠ iter k 33992225 ∧
    iter k 15111442 ≠ iter k 136002977 ∧
    iter k 60421906 ≠ iter k 543797153 ∧
    iter k 241700626 ≠ iter k 2175305633 ∧
    iter k 123756375826 ≠ iter k 1113807382433 ∧
    iter k 495015194386 ≠ iter k 4455136749473 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1639

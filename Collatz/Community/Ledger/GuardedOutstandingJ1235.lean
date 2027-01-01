set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1235.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1235, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1235 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1235.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1235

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










/-- Cell 0 at j = 1235: u = 0 + 1235*2 = 2470, B = 1422802, arrivals 130/138. -/
theorem cell0_arrivals :
    iter 130 1422802 = 1 ∧ iter 138 12805217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1422802 ↔ P 12805217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 1422802 = iter 137 12805217 := by
  decide +kernel
/-- Cell 1 at j = 1235: u = 1 + 1235*4 = 4941, B = 2846098, arrivals 85/158. -/
theorem cell1_arrivals :
    iter 85 2846098 = 1 ∧ iter 158 25614881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2846098 ↔ P 25614881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2846098 ≠ iter k 25614881 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1235: u = 7 + 1235*8 = 9887, B = 5694994, arrivals 159/159. -/
theorem cell2_arrivals :
    iter 159 5694994 = 1 ∧ iter 159 51254945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5694994 ↔ P 51254945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 71, value 3260. -/
theorem cell2_meet : iter 71 5694994 = iter 71 51254945 := by
  decide +kernel
/-- Cell 3 at j = 1235: u = 11 + 1235*16 = 19771, B = 11388178, arrivals 155/155. -/
theorem cell3_arrivals :
    iter 155 11388178 = 1 ∧ iter 155 102493601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11388178 ↔ P 102493601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 121, value 3575. -/
theorem cell3_meet : iter 121 11388178 = iter 121 102493601 := by
  decide +kernel
/-- Cell 4 at j = 1235: u = 19 + 1235*32 = 39539, B = 22774546, arrivals 180/161. -/
theorem cell4_arrivals :
    iter 180 22774546 = 1 ∧ iter 161 204970913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22774546 ↔ P 204970913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 22774546 ≠ iter k 204970913 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1235: u = 3 + 1235*64 = 79043, B = 45528850, arrivals 143/173. -/
theorem cell5_arrivals :
    iter 143 45528850 = 1 ∧ iter 173 409759649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45528850 ↔ P 409759649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 2. -/
theorem cell5_meet : iter 172 45528850 = iter 172 409759649 := by
  decide +kernel
/-- Cell 6 at j = 1235: u = 99 + 1235*128 = 158179, B = 91111186, arrivals 109/109. -/
theorem cell6_arrivals :
    iter 109 91111186 = 1 ∧ iter 109 820000673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91111186 ↔ P 820000673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 4870244. -/
theorem cell6_meet : iter 28 91111186 = iter 28 820000673 := by
  decide +kernel
/-- Cell 7 at j = 1235: u = 35 + 1235*256 = 316195, B = 182128402, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 182128402 = 1 ∧ iter 137 1639155617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182128402 ↔ P 1639155617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 61537745. -/
theorem cell7_meet : iter 19 182128402 = iter 19 1639155617 := by
  decide +kernel
/-- Cell 8 at j = 1235: u = 419 + 1235*512 = 632739, B = 364457746, arrivals 165/146. -/
theorem cell8_arrivals :
    iter 165 364457746 = 1 ∧ iter 146 3280119713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364457746 ↔ P 3280119713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 364457746 ≠ iter k 3280119713 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1235: u = 675 + 1235*1024 = 1265315, B = 728821522, arrivals 77/128. -/
theorem cell9_arrivals :
    iter 77 728821522 = 1 ∧ iter 128 6559393697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 728821522 ↔ P 6559393697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 728821522 ≠ iter k 6559393697 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1235: u = 163 + 1235*2048 = 2529443, B = 1456959250, arrivals 113/148. -/
theorem cell10_arrivals :
    iter 113 1456959250 = 1 ∧ iter 148 13112633249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1456959250 ↔ P 13112633249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1456959250 ≠ iter k 13112633249 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1235: u = 1187 + 1235*4096 = 5059747, B = 2914414354, arrivals 141/149. -/
theorem cell11_arrivals :
    iter 141 2914414354 = 1 ∧ iter 149 26229729185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2914414354 ↔ P 26229729185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 148, value 2. -/
theorem cell11_meet : iter 148 2914414354 = iter 148 26229729185 := by
  decide +kernel
/-- Cell 12 at j = 1235: u = 7331 + 1235*8192 = 10124451, B = 5831683858, arrivals 169/272. -/
theorem cell12_arrivals :
    iter 169 5831683858 = 1 ∧ iter 272 52485154721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5831683858 ↔ P 52485154721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5831683858 ≠ iter k 52485154721 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1235: u = 3235 + 1235*16384 = 20237475, B = 11656785682, arrivals 86/151. -/
theorem cell13_arrivals :
    iter 86 11656785682 = 1 ∧ iter 151 104911071137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11656785682 ↔ P 104911071137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11656785682 ≠ iter k 104911071137 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1235: u = 11427 + 1235*32768 = 40479907, B = 23316426514, arrivals 152/198. -/
theorem cell14_arrivals :
    iter 152 23316426514 = 1 ∧ iter 198 209847838625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23316426514 ↔ P 209847838625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 197, value 2. -/
theorem cell14_meet : iter 197 23316426514 = iter 197 209847838625 := by
  decide +kernel
/-- Cell 16 at j = 1235: u = 27811 + 1235*131072 = 161901731, B = 93255397138, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 93255397138 = 1 ∧ iter 154 839298574241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93255397138 ↔ P 839298574241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 415404956. -/
theorem cell16_meet : iter 30 93255397138 = iter 30 839298574241 := by
  decide +kernel
/-- Cell 17 at j = 1235: u = 224419 + 1235*262144 = 323972259, B = 186608021266, arrivals 169/155. -/
theorem cell17_arrivals :
    iter 169 186608021266 = 1 ∧ iter 155 1679472191393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186608021266 ↔ P 1679472191393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 168, value 2. -/
theorem cell17_meet : iter 168 186608021266 = iter 168 1679472191393 := by
  decide +kernel
/-- Cell 18 at j = 1235: u = 93347 + 1235*524288 = 647589027, B = 373011279634, arrivals 91/156. -/
theorem cell18_arrivals :
    iter 91 373011279634 = 1 ∧ iter 156 3357101516705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373011279634 ↔ P 3357101516705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 373011279634 ≠ iter k 3357101516705 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1235: u = 409824419 + 1235*452984832 = 559846091939, B = 322471348956946, arrivals 275/275. -/
theorem cell28_arrivals :
    iter 275 322471348956946 = 1 ∧ iter 275 2902242140612513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322471348956946 ↔ P 2902242140612513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 93, value 288588656. -/
theorem cell28_meet : iter 93 322471348956946 = iter 93 2902242140612513 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1235: [1, 4, 8, 9, 10, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2846098 ≠ iter k 25614881 ∧
    iter k 22774546 ≠ iter k 204970913 ∧
    iter k 364457746 ≠ iter k 3280119713 ∧
    iter k 728821522 ≠ iter k 6559393697 ∧
    iter k 1456959250 ≠ iter k 13112633249 ∧
    iter k 5831683858 ≠ iter k 52485154721 ∧
    iter k 11656785682 ≠ iter k 104911071137 ∧
    iter k 373011279634 ≠ iter k 3357101516705 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1235

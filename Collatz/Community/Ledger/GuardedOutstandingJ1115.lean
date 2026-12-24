set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1115.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1115, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1115 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1115.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1115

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










/-- Cell 0 at j = 1115: u = 0 + 1115*2 = 2230, B = 1284562, arrivals 141/84. -/
theorem cell0_arrivals :
    iter 141 1284562 = 1 ∧ iter 84 11561057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1284562 ↔ P 11561057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1284562 ≠ iter k 11561057 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1115: u = 1 + 1115*4 = 4461, B = 2569618, arrivals 188/107. -/
theorem cell1_arrivals :
    iter 188 2569618 = 1 ∧ iter 107 23126561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2569618 ↔ P 23126561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2569618 ≠ iter k 23126561 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1115: u = 7 + 1115*8 = 8927, B = 5142034, arrivals 154/181. -/
theorem cell2_arrivals :
    iter 154 5142034 = 1 ∧ iter 181 46278305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5142034 ↔ P 46278305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5142034 ≠ iter k 46278305 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1115: u = 11 + 1115*16 = 17851, B = 10282258, arrivals 144/163. -/
theorem cell3_arrivals :
    iter 144 10282258 = 1 ∧ iter 163 92540321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10282258 ↔ P 92540321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10282258 ≠ iter k 92540321 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1115: u = 19 + 1115*32 = 35699, B = 20562706, arrivals 164/145. -/
theorem cell4_arrivals :
    iter 164 20562706 = 1 ∧ iter 145 185064353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20562706 ↔ P 185064353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 20562706 ≠ iter k 185064353 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1115: u = 3 + 1115*64 = 71363, B = 41105170, arrivals 108/154. -/
theorem cell5_arrivals :
    iter 108 41105170 = 1 ∧ iter 154 369946529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41105170 ↔ P 369946529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 41105170 = iter 153 369946529 := by
  decide +kernel
/-- Cell 6 at j = 1115: u = 99 + 1115*128 = 142819, B = 82263826, arrivals 174/193. -/
theorem cell6_arrivals :
    iter 174 82263826 = 1 ∧ iter 193 740374433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82263826 ↔ P 740374433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 82263826 ≠ iter k 740374433 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1115: u = 35 + 1115*256 = 285475, B = 164433682, arrivals 129/232. -/
theorem cell7_arrivals :
    iter 129 164433682 = 1 ∧ iter 232 1479903137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164433682 ↔ P 1479903137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 164433682 ≠ iter k 1479903137 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1115: u = 419 + 1115*512 = 571299, B = 329068306, arrivals 187/176. -/
theorem cell8_arrivals :
    iter 187 329068306 = 1 ∧ iter 176 2961614753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329068306 ↔ P 2961614753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 329068306 ≠ iter k 2961614753 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1115: u = 675 + 1115*1024 = 1142435, B = 658042642, arrivals 169/123. -/
theorem cell9_arrivals :
    iter 169 658042642 = 1 ∧ iter 123 5922383777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 658042642 ↔ P 5922383777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 168, value 2. -/
theorem cell9_meet : iter 168 658042642 = iter 168 5922383777 := by
  decide +kernel
/-- Cell 10 at j = 1115: u = 163 + 1115*2048 = 2283683, B = 1315401490, arrivals 170/170. -/
theorem cell10_arrivals :
    iter 170 1315401490 = 1 ∧ iter 170 11838613409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1315401490 ↔ P 11838613409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 79, value 79373. -/
theorem cell10_meet : iter 79 1315401490 = iter 79 11838613409 := by
  decide +kernel
/-- Cell 11 at j = 1115: u = 1187 + 1115*4096 = 4568227, B = 2631298834, arrivals 228/114. -/
theorem cell11_arrivals :
    iter 228 2631298834 = 1 ∧ iter 114 23681689505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2631298834 ↔ P 23681689505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 227, value 2. -/
theorem cell11_meet : iter 227 2631298834 = iter 227 23681689505 := by
  decide +kernel
/-- Cell 12 at j = 1115: u = 7331 + 1115*8192 = 9141411, B = 5265452818, arrivals 191/180. -/
theorem cell12_arrivals :
    iter 191 5265452818 = 1 ∧ iter 180 47389075361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5265452818 ↔ P 47389075361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5265452818 ≠ iter k 47389075361 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1115: u = 3235 + 1115*16384 = 18271395, B = 10524323602, arrivals 135/181. -/
theorem cell13_arrivals :
    iter 135 10524323602 = 1 ∧ iter 181 94718912417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10524323602 ↔ P 94718912417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 180, value 2. -/
theorem cell13_meet : iter 180 10524323602 = iter 180 94718912417 := by
  decide +kernel
/-- Cell 14 at j = 1115: u = 11427 + 1115*32768 = 36547747, B = 21051502354, arrivals 155/239. -/
theorem cell14_arrivals :
    iter 155 21051502354 = 1 ∧ iter 239 189463521185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21051502354 ↔ P 189463521185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 238, value 2. -/
theorem cell14_meet : iter 238 21051502354 = iter 238 189463521185 := by
  decide +kernel
/-- Cell 16 at j = 1115: u = 27811 + 1115*131072 = 146173091, B = 84195700498, arrivals 214/214. -/
theorem cell16_arrivals :
    iter 214 84195700498 = 1 ∧ iter 214 757761304481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84195700498 ↔ P 757761304481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 166688291. -/
theorem cell16_meet : iter 28 84195700498 = iter 28 757761304481 := by
  decide +kernel
/-- Cell 17 at j = 1115: u = 224419 + 1115*262144 = 292514979, B = 168488627986, arrivals 242/158. -/
theorem cell17_arrivals :
    iter 242 168488627986 = 1 ∧ iter 158 1516397651873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168488627986 ↔ P 1516397651873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 241, value 2. -/
theorem cell17_meet : iter 241 168488627986 = iter 241 1516397651873 := by
  decide +kernel
/-- Cell 18 at j = 1115: u = 93347 + 1115*524288 = 584674467, B = 336772493074, arrivals 140/243. -/
theorem cell18_arrivals :
    iter 140 336772493074 = 1 ∧ iter 243 3030952437665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336772493074 ↔ P 3030952437665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 336772493074 ≠ iter k 3030952437665 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1115: u = 409824419 + 1115*452984832 = 505487912099, B = 291161037369106, arrivals 191/191. -/
theorem cell28_arrivals :
    iter 191 291161037369106 = 1 ∧ iter 191 2620449336321953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291161037369106 ↔ P 2620449336321953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 167, value 692. -/
theorem cell28_meet : iter 167 291161037369106 = iter 167 2620449336321953 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1115: [0, 1, 2, 3, 4, 6, 7, 8, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1284562 ≠ iter k 11561057 ∧
    iter k 2569618 ≠ iter k 23126561 ∧
    iter k 5142034 ≠ iter k 46278305 ∧
    iter k 10282258 ≠ iter k 92540321 ∧
    iter k 20562706 ≠ iter k 185064353 ∧
    iter k 82263826 ≠ iter k 740374433 ∧
    iter k 164433682 ≠ iter k 1479903137 ∧
    iter k 329068306 ≠ iter k 2961614753 ∧
    iter k 5265452818 ≠ iter k 47389075361 ∧
    iter k 336772493074 ≠ iter k 3030952437665 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1115

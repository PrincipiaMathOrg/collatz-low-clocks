set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3348.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3348, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3348 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3348.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3348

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










/-- Cell 0 at j = 3348: u = 0 + 3348*2 = 6696, B = 3856978, arrivals 103/160. -/
theorem cell0_arrivals :
    iter 103 3856978 = 1 ∧ iter 160 34712801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3856978 ↔ P 34712801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3856978 ≠ iter k 34712801 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3348: u = 1 + 3348*4 = 13393, B = 7714450, arrivals 53/142. -/
theorem cell1_arrivals :
    iter 53 7714450 = 1 ∧ iter 142 69430049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7714450 ↔ P 69430049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7714450 ≠ iter k 69430049 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3348: u = 7 + 3348*8 = 26791, B = 15431698, arrivals 162/143. -/
theorem cell2_arrivals :
    iter 162 15431698 = 1 ∧ iter 143 138885281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15431698 ↔ P 138885281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15431698 ≠ iter k 138885281 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3348: u = 11 + 3348*16 = 53579, B = 30861586, arrivals 152/228. -/
theorem cell3_arrivals :
    iter 152 30861586 = 1 ∧ iter 228 277754273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30861586 ↔ P 277754273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 227, value 2. -/
theorem cell3_meet : iter 227 30861586 = iter 227 277754273 := by
  decide +kernel
/-- Cell 4 at j = 3348: u = 19 + 3348*32 = 107155, B = 61721362, arrivals 126/126. -/
theorem cell4_arrivals :
    iter 126 61721362 = 1 ∧ iter 126 555492257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61721362 ↔ P 555492257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 29, value 549875. -/
theorem cell4_meet : iter 29 61721362 = iter 29 555492257 := by
  decide +kernel
/-- Cell 5 at j = 3348: u = 3 + 3348*64 = 214275, B = 123422482, arrivals 127/154. -/
theorem cell5_arrivals :
    iter 127 123422482 = 1 ∧ iter 154 1110802337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123422482 ↔ P 1110802337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 123422482 ≠ iter k 1110802337 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3348: u = 99 + 3348*128 = 428643, B = 246898450, arrivals 155/231. -/
theorem cell6_arrivals :
    iter 155 246898450 = 1 ∧ iter 231 2222086049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246898450 ↔ P 2222086049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 230, value 2. -/
theorem cell6_meet : iter 230 246898450 = iter 230 2222086049 := by
  decide +kernel
/-- Cell 7 at j = 3348: u = 35 + 3348*256 = 857123, B = 493702930, arrivals 232/232. -/
theorem cell7_arrivals :
    iter 232 493702930 = 1 ∧ iter 232 4443326369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493702930 ↔ P 4443326369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 49426040. -/
theorem cell7_meet : iter 16 493702930 = iter 16 4443326369 := by
  decide +kernel
/-- Cell 8 at j = 3348: u = 419 + 3348*512 = 1714595, B = 987606802, arrivals 111/149. -/
theorem cell8_arrivals :
    iter 111 987606802 = 1 ∧ iter 149 8888461217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 987606802 ↔ P 8888461217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 148, value 2. -/
theorem cell8_meet : iter 148 987606802 = iter 148 8888461217 := by
  decide +kernel
/-- Cell 9 at j = 3348: u = 675 + 3348*1024 = 3429027, B = 1975119634, arrivals 131/131. -/
theorem cell9_arrivals :
    iter 131 1975119634 = 1 ∧ iter 131 17776076705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1975119634 ↔ P 17776076705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 70385159. -/
theorem cell9_meet : iter 27 1975119634 = iter 27 17776076705 := by
  decide +kernel
/-- Cell 10 at j = 3348: u = 163 + 3348*2048 = 6856867, B = 3949555474, arrivals 151/235. -/
theorem cell10_arrivals :
    iter 151 3949555474 = 1 ∧ iter 235 35545999265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3949555474 ↔ P 35545999265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 234, value 2. -/
theorem cell10_meet : iter 234 3949555474 = iter 234 35545999265 := by
  decide +kernel
/-- Cell 11 at j = 3348: u = 1187 + 3348*4096 = 13714595, B = 7899606802, arrivals 190/133. -/
theorem cell11_arrivals :
    iter 190 7899606802 = 1 ∧ iter 133 71096461217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7899606802 ↔ P 71096461217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7899606802 ≠ iter k 71096461217 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3348: u = 7331 + 3348*8192 = 27434147, B = 15802068754, arrivals 96/134. -/
theorem cell12_arrivals :
    iter 96 15802068754 = 1 ∧ iter 134 142218618785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15802068754 ↔ P 142218618785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 133, value 2. -/
theorem cell12_meet : iter 133 15802068754 = iter 133 142218618785 := by
  decide +kernel
/-- Cell 13 at j = 3348: u = 3235 + 3348*16384 = 54856867, B = 31597555474, arrivals 181/181. -/
theorem cell13_arrivals :
    iter 181 31597555474 = 1 ∧ iter 181 284377999265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31597555474 ↔ P 284377999265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 45, value 2282739236. -/
theorem cell13_meet : iter 45 31597555474 = iter 45 284377999265 := by
  decide +kernel
/-- Cell 14 at j = 3348: u = 11427 + 3348*32768 = 109718691, B = 63197966098, arrivals 239/182. -/
theorem cell14_arrivals :
    iter 239 63197966098 = 1 ∧ iter 182 568781694881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63197966098 ↔ P 568781694881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 63197966098 ≠ iter k 568781694881 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3348: u = 27811 + 3348*131072 = 438856867, B = 252781555474, arrivals 168/168. -/
theorem cell16_arrivals :
    iter 168 252781555474 = 1 ∧ iter 168 2275033999265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252781555474 ↔ P 2275033999265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 62, value 304710248. -/
theorem cell16_meet : iter 62 252781555474 = iter 62 2275033999265 := by
  decide +kernel
/-- Cell 17 at j = 3348: u = 224419 + 3348*262144 = 877882531, B = 505660337938, arrivals 196/139. -/
theorem cell17_arrivals :
    iter 196 505660337938 = 1 ∧ iter 139 4550943041441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505660337938 ↔ P 4550943041441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 505660337938 ≠ iter k 4550943041441 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3348: u = 93347 + 3348*524288 = 1755409571, B = 1011115912978, arrivals 102/197. -/
theorem cell18_arrivals :
    iter 102 1011115912978 = 1 ∧ iter 197 9100043216801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1011115912978 ↔ P 9100043216801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1011115912978 ≠ iter k 9100043216801 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3348: u = 409824419 + 3348*452984832 = 1517003041955, B = 873793752166162, arrivals 248/248. -/
theorem cell28_arrivals :
    iter 248 873793752166162 = 1 ∧ iter 248 7864143769495457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 873793752166162 ↔ P 7864143769495457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 94, value 130330424. -/
theorem cell28_meet : iter 94 873793752166162 = iter 94 7864143769495457 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3348: [0, 1, 2, 5, 11, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3856978 ≠ iter k 34712801 ∧
    iter k 7714450 ≠ iter k 69430049 ∧
    iter k 15431698 ≠ iter k 138885281 ∧
    iter k 123422482 ≠ iter k 1110802337 ∧
    iter k 7899606802 ≠ iter k 71096461217 ∧
    iter k 63197966098 ≠ iter k 568781694881 ∧
    iter k 505660337938 ≠ iter k 4550943041441 ∧
    iter k 1011115912978 ≠ iter k 9100043216801 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3348

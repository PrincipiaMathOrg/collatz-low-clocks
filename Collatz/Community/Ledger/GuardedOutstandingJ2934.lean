set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2934.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2934, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2934 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2934.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2934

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










/-- Cell 0 at j = 2934: u = 0 + 2934*2 = 5868, B = 3380050, arrivals 90/60. -/
theorem cell0_arrivals :
    iter 90 3380050 = 1 ∧ iter 60 30420449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3380050 ↔ P 30420449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 89, value 2. -/
theorem cell0_meet : iter 89 3380050 = iter 89 30420449 := by
  decide +kernel
/-- Cell 1 at j = 2934: u = 1 + 2934*4 = 11737, B = 6760594, arrivals 91/91. -/
theorem cell1_arrivals :
    iter 91 6760594 = 1 ∧ iter 91 60845345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6760594 ↔ P 60845345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 542072. -/
theorem cell1_meet : iter 29 6760594 = iter 29 60845345 := by
  decide +kernel
/-- Cell 2 at j = 2934: u = 7 + 2934*8 = 23479, B = 13523986, arrivals 108/138. -/
theorem cell2_arrivals :
    iter 108 13523986 = 1 ∧ iter 138 121715873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13523986 ↔ P 121715873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 137, value 2. -/
theorem cell2_meet : iter 137 13523986 = iter 137 121715873 := by
  decide +kernel
/-- Cell 3 at j = 2934: u = 11 + 2934*16 = 46955, B = 27046162, arrivals 93/77. -/
theorem cell3_arrivals :
    iter 93 27046162 = 1 ∧ iter 77 243415457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27046162 ↔ P 243415457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 92, value 2. -/
theorem cell3_meet : iter 92 27046162 = iter 92 243415457 := by
  decide +kernel
/-- Cell 4 at j = 2934: u = 19 + 2934*32 = 93907, B = 54090514, arrivals 110/110. -/
theorem cell4_arrivals :
    iter 110 54090514 = 1 ∧ iter 110 486814625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54090514 ↔ P 486814625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 72, value 1721. -/
theorem cell4_meet : iter 72 54090514 = iter 72 486814625 := by
  decide +kernel
/-- Cell 5 at j = 2934: u = 3 + 2934*64 = 187779, B = 108160786, arrivals 214/130. -/
theorem cell5_arrivals :
    iter 214 108160786 = 1 ∧ iter 130 973447073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108160786 ↔ P 973447073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 213, value 2. -/
theorem cell5_meet : iter 213 108160786 = iter 213 973447073 := by
  decide +kernel
/-- Cell 6 at j = 2934: u = 99 + 2934*128 = 375651, B = 216375058, arrivals 169/215. -/
theorem cell6_arrivals :
    iter 169 216375058 = 1 ∧ iter 215 1947375521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216375058 ↔ P 1947375521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 214, value 2. -/
theorem cell6_meet : iter 214 216375058 = iter 214 1947375521 := by
  decide +kernel
/-- Cell 7 at j = 2934: u = 35 + 2934*256 = 751139, B = 432656146, arrivals 170/97. -/
theorem cell7_arrivals :
    iter 170 432656146 = 1 ∧ iter 97 3893905313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432656146 ↔ P 3893905313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 432656146 ≠ iter k 3893905313 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2934: u = 419 + 2934*512 = 1502627, B = 865513234, arrivals 171/190. -/
theorem cell8_arrivals :
    iter 171 865513234 = 1 ∧ iter 190 7789619105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 865513234 ↔ P 7789619105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 865513234 ≠ iter k 7789619105 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2934: u = 675 + 2934*1024 = 3005091, B = 1730932498, arrivals 153/191. -/
theorem cell9_arrivals :
    iter 153 1730932498 = 1 ∧ iter 191 15578392481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1730932498 ↔ P 15578392481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 190, value 2. -/
theorem cell9_meet : iter 190 1730932498 = iter 190 15578392481 := by
  decide +kernel
/-- Cell 10 at j = 2934: u = 163 + 2934*2048 = 6008995, B = 3461181202, arrivals 135/135. -/
theorem cell10_arrivals :
    iter 135 3461181202 = 1 ∧ iter 135 31150630817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3461181202 ↔ P 31150630817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 93, value 27884. -/
theorem cell10_meet : iter 93 3461181202 = iter 93 31150630817 := by
  decide +kernel
/-- Cell 11 at j = 2934: u = 1187 + 2934*4096 = 12018851, B = 6922858258, arrivals 101/212. -/
theorem cell11_arrivals :
    iter 101 6922858258 = 1 ∧ iter 212 62305724321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6922858258 ↔ P 62305724321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6922858258 ≠ iter k 62305724321 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2934: u = 7331 + 2934*8192 = 24042659, B = 13848571666, arrivals 175/194. -/
theorem cell12_arrivals :
    iter 175 13848571666 = 1 ∧ iter 194 124637144993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13848571666 ↔ P 124637144993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13848571666 ≠ iter k 124637144993 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2934: u = 3235 + 2934*16384 = 48073891, B = 27690561298, arrivals 214/184. -/
theorem cell13_arrivals :
    iter 214 27690561298 = 1 ∧ iter 184 249215051681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27690561298 ↔ P 249215051681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 213, value 2. -/
theorem cell13_meet : iter 213 27690561298 = iter 213 249215051681 := by
  decide +kernel
/-- Cell 14 at j = 2934: u = 11427 + 2934*32768 = 96152739, B = 55383977746, arrivals 142/104. -/
theorem cell14_arrivals :
    iter 142 55383977746 = 1 ∧ iter 104 498455799713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55383977746 ↔ P 498455799713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 141, value 2. -/
theorem cell14_meet : iter 141 55383977746 = iter 141 498455799713 := by
  decide +kernel
/-- Cell 16 at j = 2934: u = 27811 + 2934*131072 = 384593059, B = 221525602066, arrivals 187/187. -/
theorem cell16_arrivals :
    iter 187 221525602066 = 1 ∧ iter 187 1993730418593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221525602066 ↔ P 1993730418593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 277532696. -/
theorem cell16_meet : iter 35 221525602066 = iter 35 1993730418593 := by
  decide +kernel
/-- Cell 17 at j = 2934: u = 224419 + 2934*262144 = 769354915, B = 443148431122, arrivals 153/180. -/
theorem cell17_arrivals :
    iter 153 443148431122 = 1 ∧ iter 180 3988335880097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443148431122 ↔ P 3988335880097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 443148431122 ≠ iter k 3988335880097 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2934: u = 93347 + 2934*524288 = 1538354339, B = 886092099346, arrivals 292/143. -/
theorem cell18_arrivals :
    iter 292 886092099346 = 1 ∧ iter 143 7974828894113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 886092099346 ↔ P 7974828894113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 886092099346 ≠ iter k 7974828894113 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2934: u = 409824419 + 2934*452984832 = 1329467321507, B = 765773177188114, arrivals 232/289. -/
theorem cell28_arrivals :
    iter 232 765773177188114 = 1 ∧ iter 289 6891958594693025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 765773177188114 ↔ P 6891958594693025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 765773177188114 ≠ iter k 6891958594693025 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2934: [7, 8, 11, 12, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 432656146 ≠ iter k 3893905313 ∧
    iter k 865513234 ≠ iter k 7789619105 ∧
    iter k 6922858258 ≠ iter k 62305724321 ∧
    iter k 13848571666 ≠ iter k 124637144993 ∧
    iter k 443148431122 ≠ iter k 3988335880097 ∧
    iter k 886092099346 ≠ iter k 7974828894113 ∧
    iter k 765773177188114 ≠ iter k 6891958594693025 :=
  ⟨cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2934

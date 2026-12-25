set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2772.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2772, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2772 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2772.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2772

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










/-- Cell 0 at j = 2772: u = 0 + 2772*2 = 5544, B = 3193426, arrivals 98/71. -/
theorem cell0_arrivals :
    iter 98 3193426 = 1 ∧ iter 71 28740833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3193426 ↔ P 28740833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3193426 ≠ iter k 28740833 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2772: u = 1 + 2772*4 = 11089, B = 6387346, arrivals 129/148. -/
theorem cell1_arrivals :
    iter 129 6387346 = 1 ∧ iter 148 57486113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6387346 ↔ P 57486113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6387346 ≠ iter k 57486113 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2772: u = 7 + 2772*8 = 22183, B = 12777490, arrivals 152/157. -/
theorem cell2_arrivals :
    iter 152 12777490 = 1 ∧ iter 157 114997409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12777490 ↔ P 114997409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12777490 ≠ iter k 114997409 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2772: u = 11 + 2772*16 = 44363, B = 25553170, arrivals 158/93. -/
theorem cell3_arrivals :
    iter 158 25553170 = 1 ∧ iter 93 229978529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25553170 ↔ P 229978529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25553170 ≠ iter k 229978529 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2772: u = 19 + 2772*32 = 88723, B = 51104530, arrivals 86/170. -/
theorem cell4_arrivals :
    iter 86 51104530 = 1 ∧ iter 170 459940769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51104530 ↔ P 459940769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 169, value 2. -/
theorem cell4_meet : iter 169 51104530 = iter 169 459940769 := by
  decide +kernel
/-- Cell 5 at j = 2772: u = 3 + 2772*64 = 177411, B = 102188818, arrivals 198/106. -/
theorem cell5_arrivals :
    iter 198 102188818 = 1 ∧ iter 106 919699361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102188818 ↔ P 919699361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 197, value 2. -/
theorem cell5_meet : iter 197 102188818 = iter 197 919699361 := by
  decide +kernel
/-- Cell 6 at j = 2772: u = 99 + 2772*128 = 354915, B = 204431122, arrivals 134/134. -/
theorem cell6_arrivals :
    iter 134 204431122 = 1 ∧ iter 134 1839880097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204431122 ↔ P 1839880097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 46, value 273500. -/
theorem cell6_meet : iter 46 204431122 = iter 46 1839880097 := by
  decide +kernel
/-- Cell 7 at j = 2772: u = 35 + 2772*256 = 709667, B = 408768274, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 408768274 = 1 ∧ iter 108 3678914465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408768274 ↔ P 3678914465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 40922984. -/
theorem cell7_meet : iter 16 408768274 = iter 16 3678914465 := by
  decide +kernel
/-- Cell 8 at j = 2772: u = 419 + 2772*512 = 1419683, B = 817737490, arrivals 98/98. -/
theorem cell8_arrivals :
    iter 98 817737490 = 1 ∧ iter 98 7359637409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 817737490 ↔ P 7359637409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 56, value 3206. -/
theorem cell8_meet : iter 56 817737490 = iter 56 7359637409 := by
  decide +kernel
/-- Cell 9 at j = 2772: u = 675 + 2772*1024 = 2839203, B = 1635381010, arrivals 99/99. -/
theorem cell9_arrivals :
    iter 99 1635381010 = 1 ∧ iter 99 14718429089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1635381010 ↔ P 14718429089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 21854351. -/
theorem cell9_meet : iter 30 1635381010 = iter 30 14718429089 := by
  decide +kernel
/-- Cell 10 at j = 2772: u = 163 + 2772*2048 = 5677219, B = 3270078226, arrivals 203/244. -/
theorem cell10_arrivals :
    iter 203 3270078226 = 1 ∧ iter 244 29430704033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3270078226 ↔ P 29430704033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3270078226 ≠ iter k 29430704033 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2772: u = 1187 + 2772*4096 = 11355299, B = 6540652306, arrivals 161/158. -/
theorem cell11_arrivals :
    iter 161 6540652306 = 1 ∧ iter 158 58865870753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6540652306 ↔ P 58865870753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6540652306 ≠ iter k 58865870753 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2772: u = 7331 + 2772*8192 = 22715555, B = 13084159762, arrivals 78/162. -/
theorem cell12_arrivals :
    iter 78 13084159762 = 1 ∧ iter 162 117757437857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13084159762 ↔ P 117757437857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 161, value 2. -/
theorem cell12_meet : iter 161 13084159762 = iter 161 117757437857 := by
  decide +kernel
/-- Cell 13 at j = 2772: u = 3235 + 2772*16384 = 45419683, B = 26161737490, arrivals 179/225. -/
theorem cell13_arrivals :
    iter 179 26161737490 = 1 ∧ iter 225 235455637409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26161737490 ↔ P 235455637409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 224, value 2. -/
theorem cell13_meet : iter 224 26161737490 = iter 224 235455637409 := by
  decide +kernel
/-- Cell 14 at j = 2772: u = 11427 + 2772*32768 = 90844323, B = 52326330130, arrivals 188/188. -/
theorem cell14_arrivals :
    iter 188 52326330130 = 1 ∧ iter 188 470936971169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52326330130 ↔ P 470936971169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 88, value 166502. -/
theorem cell14_meet : iter 88 52326330130 = iter 88 470936971169 := by
  decide +kernel
/-- Cell 16 at j = 2772: u = 27811 + 2772*131072 = 363359395, B = 209295011602, arrivals 144/171. -/
theorem cell16_arrivals :
    iter 144 209295011602 = 1 ∧ iter 171 1883655104417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209295011602 ↔ P 1883655104417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 209295011602 ≠ iter k 1883655104417 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2772: u = 224419 + 2772*262144 = 726887587, B = 418687250194, arrivals 107/283. -/
theorem cell17_arrivals :
    iter 107 418687250194 = 1 ∧ iter 283 3768185251745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418687250194 ↔ P 3768185251745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 282, value 2. -/
theorem cell17_meet : iter 282 418687250194 = iter 282 3768185251745 := by
  decide +kernel
/-- Cell 18 at j = 2772: u = 93347 + 2772*524288 = 1453419683, B = 837169737490, arrivals 211/230. -/
theorem cell18_arrivals :
    iter 211 837169737490 = 1 ∧ iter 230 7534527637409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 837169737490 ↔ P 7534527637409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 837169737490 ≠ iter k 7534527637409 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2772: u = 409824419 + 2772*452984832 = 1256083778723, B = 723504256544530, arrivals 205/205. -/
theorem cell28_arrivals :
    iter 205 723504256544530 = 1 ∧ iter 205 6511538308900769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 723504256544530 ↔ P 6511538308900769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 80, value 2425327391. -/
theorem cell28_meet : iter 80 723504256544530 = iter 80 6511538308900769 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2772: [0, 1, 2, 3, 10, 11, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3193426 ≠ iter k 28740833 ∧
    iter k 6387346 ≠ iter k 57486113 ∧
    iter k 12777490 ≠ iter k 114997409 ∧
    iter k 25553170 ≠ iter k 229978529 ∧
    iter k 3270078226 ≠ iter k 29430704033 ∧
    iter k 6540652306 ≠ iter k 58865870753 ∧
    iter k 209295011602 ≠ iter k 1883655104417 ∧
    iter k 837169737490 ≠ iter k 7534527637409 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2772

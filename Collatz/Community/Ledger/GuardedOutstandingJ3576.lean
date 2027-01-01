set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3576.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3576, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3576 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3576.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3576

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










/-- Cell 0 at j = 3576: u = 0 + 3576*2 = 7152, B = 4119634, arrivals 214/138. -/
theorem cell0_arrivals :
    iter 214 4119634 = 1 ∧ iter 138 37076705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4119634 ↔ P 37076705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 213, value 2. -/
theorem cell0_meet : iter 213 4119634 = iter 213 37076705 := by
  decide +kernel
/-- Cell 1 at j = 3576: u = 1 + 3576*4 = 14305, B = 8239762, arrivals 104/158. -/
theorem cell1_arrivals :
    iter 104 8239762 = 1 ∧ iter 158 74157857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8239762 ↔ P 74157857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 157, value 2. -/
theorem cell1_meet : iter 157 8239762 = iter 157 74157857 := by
  decide +kernel
/-- Cell 2 at j = 3576: u = 7 + 3576*8 = 28615, B = 16482322, arrivals 170/143. -/
theorem cell2_arrivals :
    iter 170 16482322 = 1 ∧ iter 143 148340897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16482322 ↔ P 148340897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16482322 ≠ iter k 148340897 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3576: u = 11 + 3576*16 = 57227, B = 32962834, arrivals 144/141. -/
theorem cell3_arrivals :
    iter 144 32962834 = 1 ∧ iter 141 296665505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32962834 ↔ P 296665505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32962834 ≠ iter k 296665505 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3576: u = 19 + 3576*32 = 114451, B = 65923858, arrivals 172/172. -/
theorem cell4_arrivals :
    iter 172 65923858 = 1 ∧ iter 172 593314721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65923858 ↔ P 593314721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 28, value 10571654. -/
theorem cell4_meet : iter 28 65923858 = iter 28 593314721 := by
  decide +kernel
/-- Cell 5 at j = 3576: u = 3 + 3576*64 = 228867, B = 131827474, arrivals 135/135. -/
theorem cell5_arrivals :
    iter 135 131827474 = 1 ∧ iter 135 1186447265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131827474 ↔ P 1186447265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 14093372. -/
theorem cell5_meet : iter 27 131827474 = iter 27 1186447265 := by
  decide +kernel
/-- Cell 6 at j = 3576: u = 99 + 3576*128 = 457827, B = 263708434, arrivals 109/174. -/
theorem cell6_arrivals :
    iter 109 263708434 = 1 ∧ iter 174 2373375905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263708434 ↔ P 2373375905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 263708434 ≠ iter k 2373375905 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3576: u = 35 + 3576*256 = 915491, B = 527322898, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 527322898 = 1 ∧ iter 145 4745906081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527322898 ↔ P 4745906081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 52791833. -/
theorem cell7_meet : iter 16 527322898 = iter 16 4745906081 := by
  decide +kernel
/-- Cell 8 at j = 3576: u = 419 + 3576*512 = 1831331, B = 1054846738, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 1054846738 = 1 ∧ iter 119 9493620641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1054846738 ↔ P 9493620641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 79202837. -/
theorem cell8_meet : iter 18 1054846738 = iter 18 9493620641 := by
  decide +kernel
/-- Cell 9 at j = 3576: u = 675 + 3576*1024 = 3662499, B = 2109599506, arrivals 147/223. -/
theorem cell9_arrivals :
    iter 147 2109599506 = 1 ∧ iter 223 18986395553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2109599506 ↔ P 18986395553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 222, value 2. -/
theorem cell9_meet : iter 222 2109599506 = iter 222 18986395553 := by
  decide +kernel
/-- Cell 10 at j = 3576: u = 163 + 3576*2048 = 7323811, B = 4218515218, arrivals 140/148. -/
theorem cell10_arrivals :
    iter 140 4218515218 = 1 ∧ iter 148 37966636961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4218515218 ↔ P 37966636961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 147, value 2. -/
theorem cell10_meet : iter 147 4218515218 = iter 147 37966636961 := by
  decide +kernel
/-- Cell 11 at j = 3576: u = 1187 + 3576*4096 = 14648483, B = 8437526290, arrivals 168/282. -/
theorem cell11_arrivals :
    iter 168 8437526290 = 1 ∧ iter 282 75937736609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8437526290 ↔ P 75937736609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 281, value 2. -/
theorem cell11_meet : iter 281 8437526290 = iter 281 75937736609 := by
  decide +kernel
/-- Cell 12 at j = 3576: u = 7331 + 3576*8192 = 29301923, B = 16877907730, arrivals 150/153. -/
theorem cell12_arrivals :
    iter 150 16877907730 = 1 ∧ iter 153 151901169569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16877907730 ↔ P 151901169569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16877907730 ≠ iter k 151901169569 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3576: u = 3235 + 3576*16384 = 58592419, B = 33749233426, arrivals 143/227. -/
theorem cell13_arrivals :
    iter 143 33749233426 = 1 ∧ iter 227 303743100833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33749233426 ↔ P 303743100833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 226, value 2. -/
theorem cell13_meet : iter 226 33749233426 = iter 226 303743100833 := by
  decide +kernel
/-- Cell 14 at j = 3576: u = 11427 + 3576*32768 = 117189795, B = 67501322002, arrivals 171/171. -/
theorem cell14_arrivals :
    iter 171 67501322002 = 1 ∧ iter 171 607511898017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67501322002 ↔ P 607511898017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 54, value 9524567. -/
theorem cell14_meet : iter 54 67501322002 = iter 54 607511898017 := by
  decide +kernel
/-- Cell 16 at j = 3576: u = 27811 + 3576*131072 = 468741283, B = 269994979090, arrivals 211/230. -/
theorem cell16_arrivals :
    iter 211 269994979090 = 1 ∧ iter 230 2429954811809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269994979090 ↔ P 2429954811809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 269994979090 ≠ iter k 2429954811809 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3576: u = 224419 + 3576*262144 = 937651363, B = 540087185170, arrivals 204/158. -/
theorem cell17_arrivals :
    iter 204 540087185170 = 1 ∧ iter 158 4860784666529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540087185170 ↔ P 4860784666529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 540087185170 = iter 203 4860784666529 := by
  decide +kernel
/-- Cell 18 at j = 3576: u = 93347 + 3576*524288 = 1874947235, B = 1079969607442, arrivals 289/289. -/
theorem cell18_arrivals :
    iter 289 1079969607442 = 1 ∧ iter 289 9719726466977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1079969607442 ↔ P 9719726466977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 45, value 11891711. -/
theorem cell18_meet : iter 45 1079969607442 = iter 45 9719726466977 := by
  decide +kernel
/-- Cell 28 at j = 3576: u = 409824419 + 3576*452984832 = 1620283583651, B = 933283344183058, arrivals 199/221. -/
theorem cell28_arrivals :
    iter 199 933283344183058 = 1 ∧ iter 221 8399550097647521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 933283344183058 ↔ P 8399550097647521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 220, value 2. -/
theorem cell28_meet : iter 220 933283344183058 = iter 220 8399550097647521 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3576: [2, 3, 6, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16482322 ≠ iter k 148340897 ∧
    iter k 32962834 ≠ iter k 296665505 ∧
    iter k 263708434 ≠ iter k 2373375905 ∧
    iter k 16877907730 ≠ iter k 151901169569 ∧
    iter k 269994979090 ≠ iter k 2429954811809 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3576

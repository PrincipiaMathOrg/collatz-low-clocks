set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3696.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3696, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3696 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3696.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3696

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










/-- Cell 0 at j = 3696: u = 0 + 3696*2 = 7392, B = 4257874, arrivals 195/100. -/
theorem cell0_arrivals :
    iter 195 4257874 = 1 ∧ iter 100 38320865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4257874 ↔ P 38320865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4257874 ≠ iter k 38320865 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3696: u = 1 + 3696*4 = 14785, B = 8516242, arrivals 153/153. -/
theorem cell1_arrivals :
    iter 153 8516242 = 1 ∧ iter 153 76646177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8516242 ↔ P 76646177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 30, value 113807. -/
theorem cell1_meet : iter 30 8516242 = iter 30 76646177 := by
  decide +kernel
/-- Cell 2 at j = 3696: u = 7 + 3696*8 = 29575, B = 17035282, arrivals 86/159. -/
theorem cell2_arrivals :
    iter 86 17035282 = 1 ∧ iter 159 153317537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17035282 ↔ P 153317537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17035282 ≠ iter k 153317537 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3696: u = 11 + 3696*16 = 59147, B = 34068754, arrivals 133/133. -/
theorem cell3_arrivals :
    iter 133 34068754 = 1 ∧ iter 133 306618785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34068754 ↔ P 306618785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 73, value 182. -/
theorem cell3_meet : iter 73 34068754 = iter 73 306618785 := by
  decide +kernel
/-- Cell 4 at j = 3696: u = 19 + 3696*32 = 118291, B = 68135698, arrivals 72/96. -/
theorem cell4_arrivals :
    iter 72 68135698 = 1 ∧ iter 96 613221281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68135698 ↔ P 613221281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 95, value 2. -/
theorem cell4_meet : iter 95 68135698 = iter 95 613221281 := by
  decide +kernel
/-- Cell 5 at j = 3696: u = 3 + 3696*64 = 236547, B = 136251154, arrivals 97/97. -/
theorem cell5_arrivals :
    iter 97 136251154 = 1 ∧ iter 97 1226260385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136251154 ↔ P 1226260385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 25895639. -/
theorem cell5_meet : iter 23 136251154 = iter 23 1226260385 := by
  decide +kernel
/-- Cell 6 at j = 3696: u = 99 + 3696*128 = 473187, B = 272555794, arrivals 163/163. -/
theorem cell6_arrivals :
    iter 163 272555794 = 1 ∧ iter 163 2453002145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272555794 ↔ P 2453002145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 45, value 729281. -/
theorem cell6_meet : iter 45 272555794 = iter 45 2453002145 := by
  decide +kernel
/-- Cell 7 at j = 3696: u = 35 + 3696*256 = 946211, B = 545017618, arrivals 202/202. -/
theorem cell7_arrivals :
    iter 202 545017618 = 1 ∧ iter 202 4905158561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545017618 ↔ P 4905158561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 54563303. -/
theorem cell7_meet : iter 16 545017618 = iter 16 4905158561 := by
  decide +kernel
/-- Cell 8 at j = 3696: u = 419 + 3696*512 = 1892771, B = 1090236178, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 1090236178 = 1 ∧ iter 111 9812125601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1090236178 ↔ P 9812125601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 81860042. -/
theorem cell8_meet : iter 18 1090236178 = iter 18 9812125601 := by
  decide +kernel
/-- Cell 9 at j = 3696: u = 675 + 3696*1024 = 3785379, B = 2180378386, arrivals 77/166. -/
theorem cell9_arrivals :
    iter 77 2180378386 = 1 ∧ iter 166 19623405473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2180378386 ↔ P 19623405473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2180378386 ≠ iter k 19623405473 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3696: u = 163 + 3696*2048 = 7569571, B = 4360072978, arrivals 113/205. -/
theorem cell10_arrivals :
    iter 113 4360072978 = 1 ∧ iter 205 39240656801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4360072978 ↔ P 39240656801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 204, value 2. -/
theorem cell10_meet : iter 204 4360072978 = iter 204 39240656801 := by
  decide +kernel
/-- Cell 11 at j = 3696: u = 1187 + 3696*4096 = 15140003, B = 8720641810, arrivals 163/298. -/
theorem cell11_arrivals :
    iter 163 8720641810 = 1 ∧ iter 298 78485776289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8720641810 ↔ P 78485776289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8720641810 ≠ iter k 78485776289 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3696: u = 7331 + 3696*8192 = 30284963, B = 17444138770, arrivals 207/207. -/
theorem cell12_arrivals :
    iter 207 17444138770 = 1 ∧ iter 207 156997248929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17444138770 ↔ P 156997248929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 79, value 350858. -/
theorem cell12_meet : iter 79 17444138770 = iter 79 156997248929 := by
  decide +kernel
/-- Cell 13 at j = 3696: u = 3235 + 3696*16384 = 60558499, B = 34881695506, arrivals 254/254. -/
theorem cell13_arrivals :
    iter 254 34881695506 = 1 ∧ iter 254 313935259553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34881695506 ↔ P 313935259553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 32, value 349605134. -/
theorem cell13_meet : iter 32 34881695506 = iter 32 313935259553 := by
  decide +kernel
/-- Cell 14 at j = 3696: u = 11427 + 3696*32768 = 121121955, B = 69766246162, arrivals 87/171. -/
theorem cell14_arrivals :
    iter 87 69766246162 = 1 ∧ iter 171 627896215457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69766246162 ↔ P 627896215457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 170, value 2. -/
theorem cell14_meet : iter 170 69766246162 = iter 170 627896215457 := by
  decide +kernel
/-- Cell 16 at j = 3696: u = 27811 + 3696*131072 = 484469923, B = 279054675730, arrivals 192/192. -/
theorem cell16_arrivals :
    iter 192 279054675730 = 1 ∧ iter 192 2511492081569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279054675730 ↔ P 2511492081569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 126, value 47. -/
theorem cell16_meet : iter 126 279054675730 = iter 126 2511492081569 := by
  decide +kernel
/-- Cell 17 at j = 3696: u = 224419 + 3696*262144 = 969108643, B = 558206578450, arrivals 169/174. -/
theorem cell17_arrivals :
    iter 169 558206578450 = 1 ∧ iter 174 5023859206049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558206578450 ↔ P 5023859206049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 558206578450 ≠ iter k 5023859206049 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3696: u = 93347 + 3696*524288 = 1937861795, B = 1116208394002, arrivals 213/121. -/
theorem cell18_arrivals :
    iter 213 1116208394002 = 1 ∧ iter 121 10045875546017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1116208394002 ↔ P 10045875546017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 212, value 2. -/
theorem cell18_meet : iter 212 1116208394002 = iter 212 10045875546017 := by
  decide +kernel
/-- Cell 28 at j = 3696: u = 409824419 + 3696*452984832 = 1674641763491, B = 964593655770898, arrivals 348/175. -/
theorem cell28_arrivals :
    iter 348 964593655770898 = 1 ∧ iter 175 8681342901938081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 964593655770898 ↔ P 8681342901938081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 964593655770898 ≠ iter k 8681342901938081 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3696: [0, 2, 9, 11, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4257874 ≠ iter k 38320865 ∧
    iter k 17035282 ≠ iter k 153317537 ∧
    iter k 2180378386 ≠ iter k 19623405473 ∧
    iter k 8720641810 ≠ iter k 78485776289 ∧
    iter k 558206578450 ≠ iter k 5023859206049 ∧
    iter k 964593655770898 ≠ iter k 8681342901938081 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell9_never_meet k, cell11_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3696

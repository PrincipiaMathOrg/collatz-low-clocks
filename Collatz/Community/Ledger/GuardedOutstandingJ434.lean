set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 434.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 434, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 434 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 434.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ434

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










/-- Cell 0 at j = 434: u = 0 + 434*2 = 868, B = 500050, arrivals 165/76. -/
theorem cell0_arrivals :
    iter 165 500050 = 1 ∧ iter 76 4500449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500050 ↔ P 4500449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 500050 ≠ iter k 4500449 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 434: u = 1 + 434*4 = 1737, B = 1000594, arrivals 63/109. -/
theorem cell1_arrivals :
    iter 63 1000594 = 1 ∧ iter 109 9005345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1000594 ↔ P 9005345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 108, value 2. -/
theorem cell1_meet : iter 108 1000594 = iter 108 9005345 := by
  decide +kernel
/-- Cell 2 at j = 434: u = 7 + 434*8 = 3479, B = 2003986, arrivals 102/78. -/
theorem cell2_arrivals :
    iter 102 2003986 = 1 ∧ iter 78 18035873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2003986 ↔ P 18035873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 101, value 2. -/
theorem cell2_meet : iter 101 2003986 = iter 101 18035873 := by
  decide +kernel
/-- Cell 3 at j = 434: u = 11 + 434*16 = 6955, B = 4006162, arrivals 130/168. -/
theorem cell3_arrivals :
    iter 130 4006162 = 1 ∧ iter 168 36055457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4006162 ↔ P 36055457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 167, value 2. -/
theorem cell3_meet : iter 167 4006162 = iter 167 36055457 := by
  decide +kernel
/-- Cell 4 at j = 434: u = 19 + 434*32 = 13907, B = 8010514, arrivals 123/112. -/
theorem cell4_arrivals :
    iter 123 8010514 = 1 ∧ iter 112 72094625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8010514 ↔ P 72094625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8010514 ≠ iter k 72094625 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 434: u = 3 + 434*64 = 27779, B = 16000786, arrivals 181/181. -/
theorem cell5_arrivals :
    iter 181 16000786 = 1 ∧ iter 181 144007073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16000786 ↔ P 144007073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 54, value 548633. -/
theorem cell5_meet : iter 54 16000786 = iter 54 144007073 := by
  decide +kernel
/-- Cell 6 at j = 434: u = 99 + 434*128 = 55651, B = 32055058, arrivals 98/114. -/
theorem cell6_arrivals :
    iter 98 32055058 = 1 ∧ iter 114 288495521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32055058 ↔ P 288495521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 113, value 2. -/
theorem cell6_meet : iter 113 32055058 = iter 113 288495521 := by
  decide +kernel
/-- Cell 7 at j = 434: u = 35 + 434*256 = 111139, B = 64016146, arrivals 83/83. -/
theorem cell7_arrivals :
    iter 83 64016146 = 1 ∧ iter 83 576145313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64016146 ↔ P 576145313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 65, value 1073. -/
theorem cell7_meet : iter 65 64016146 = iter 65 576145313 := by
  decide +kernel
/-- Cell 8 at j = 434: u = 419 + 434*512 = 222627, B = 128233234, arrivals 173/173. -/
theorem cell8_arrivals :
    iter 173 128233234 = 1 ∧ iter 173 1154099105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128233234 ↔ P 1154099105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 21663794. -/
theorem cell8_meet : iter 20 128233234 = iter 20 1154099105 := by
  decide +kernel
/-- Cell 9 at j = 434: u = 675 + 434*1024 = 445091, B = 256372498, arrivals 174/174. -/
theorem cell9_arrivals :
    iter 174 256372498 = 1 ∧ iter 174 2307352481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256372498 ↔ P 2307352481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 108, value 47. -/
theorem cell9_meet : iter 108 256372498 = iter 108 2307352481 := by
  decide +kernel
/-- Cell 10 at j = 434: u = 163 + 434*2048 = 888995, B = 512061202, arrivals 86/175. -/
theorem cell10_arrivals :
    iter 86 512061202 = 1 ∧ iter 175 4608550817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512061202 ↔ P 4608550817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 512061202 ≠ iter k 4608550817 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 434: u = 1187 + 434*4096 = 1778851, B = 1024618258, arrivals 203/203. -/
theorem cell11_arrivals :
    iter 203 1024618258 = 1 ∧ iter 203 9221564321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1024618258 ↔ P 9221564321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 140, value 1343. -/
theorem cell11_meet : iter 140 1024618258 = iter 140 9221564321 := by
  decide +kernel
/-- Cell 12 at j = 434: u = 7331 + 434*8192 = 3562659, B = 2052091666, arrivals 93/177. -/
theorem cell12_arrivals :
    iter 93 2052091666 = 1 ∧ iter 177 18468824993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2052091666 ↔ P 18468824993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 2052091666 = iter 176 18468824993 := by
  decide +kernel
/-- Cell 13 at j = 434: u = 3235 + 434*16384 = 7113891, B = 4097601298, arrivals 159/216. -/
theorem cell13_arrivals :
    iter 159 4097601298 = 1 ∧ iter 216 36878411681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4097601298 ↔ P 36878411681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4097601298 ≠ iter k 36878411681 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 434: u = 11427 + 434*32768 = 14232739, B = 8198057746, arrivals 144/144. -/
theorem cell14_arrivals :
    iter 144 8198057746 = 1 ∧ iter 144 73782519713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8198057746 ↔ P 73782519713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 67, value 308819. -/
theorem cell14_meet : iter 67 8198057746 = iter 67 73782519713 := by
  decide +kernel
/-- Cell 16 at j = 434: u = 27811 + 434*131072 = 56913059, B = 32781922066, arrivals 219/146. -/
theorem cell16_arrivals :
    iter 219 32781922066 = 1 ∧ iter 146 295037298593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32781922066 ↔ P 295037298593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 32781922066 ≠ iter k 295037298593 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 434: u = 224419 + 434*262144 = 113994915, B = 65661071122, arrivals 155/201. -/
theorem cell17_arrivals :
    iter 155 65661071122 = 1 ∧ iter 201 590949640097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65661071122 ↔ P 590949640097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 200, value 2. -/
theorem cell17_meet : iter 200 65661071122 = iter 200 590949640097 := by
  decide +kernel
/-- Cell 18 at j = 434: u = 93347 + 434*524288 = 227634339, B = 131117379346, arrivals 278/278. -/
theorem cell18_arrivals :
    iter 278 131117379346 = 1 ∧ iter 278 1180056414113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131117379346 ↔ P 1180056414113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 85, value 1112564. -/
theorem cell18_meet : iter 85 131117379346 = iter 85 1180056414113 := by
  decide +kernel
/-- Cell 28 at j = 434: u = 409824419 + 434*452984832 = 197005241507, B = 113475019108114, arrivals 253/272. -/
theorem cell28_arrivals :
    iter 253 113475019108114 = 1 ∧ iter 272 1021275171973025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113475019108114 ↔ P 1021275171973025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 113475019108114 ≠ iter k 1021275171973025 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 434: [0, 4, 10, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 500050 ≠ iter k 4500449 ∧
    iter k 8010514 ≠ iter k 72094625 ∧
    iter k 512061202 ≠ iter k 4608550817 ∧
    iter k 4097601298 ≠ iter k 36878411681 ∧
    iter k 32781922066 ≠ iter k 295037298593 ∧
    iter k 113475019108114 ≠ iter k 1021275171973025 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ434

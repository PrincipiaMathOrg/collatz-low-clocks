set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1441.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1441, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1441 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1441.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1441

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










/-- Cell 0 at j = 1441: u = 0 + 1441*2 = 2882, B = 1660114, arrivals 70/181. -/
theorem cell0_arrivals :
    iter 70 1660114 = 1 ∧ iter 181 14941025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1660114 ↔ P 14941025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1660114 ≠ iter k 14941025 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1441: u = 1 + 1441*4 = 5765, B = 3320722, arrivals 117/71. -/
theorem cell1_arrivals :
    iter 117 3320722 = 1 ∧ iter 71 29886497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3320722 ↔ P 29886497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 116, value 2. -/
theorem cell1_meet : iter 116 3320722 = iter 116 29886497 := by
  decide +kernel
/-- Cell 2 at j = 1441: u = 7 + 1441*8 = 11535, B = 6644242, arrivals 118/248. -/
theorem cell2_arrivals :
    iter 118 6644242 = 1 ∧ iter 248 59798177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6644242 ↔ P 59798177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 247, value 2. -/
theorem cell2_meet : iter 247 6644242 = iter 247 59798177 := by
  decide +kernel
/-- Cell 3 at j = 1441: u = 11 + 1441*16 = 23067, B = 13286674, arrivals 73/127. -/
theorem cell3_arrivals :
    iter 73 13286674 = 1 ∧ iter 127 119580065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13286674 ↔ P 119580065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 126, value 2. -/
theorem cell3_meet : iter 126 13286674 = iter 126 119580065 := by
  decide +kernel
/-- Cell 4 at j = 1441: u = 19 + 1441*32 = 46131, B = 26571538, arrivals 96/82. -/
theorem cell4_arrivals :
    iter 96 26571538 = 1 ∧ iter 82 239143841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26571538 ↔ P 239143841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 95, value 2. -/
theorem cell4_meet : iter 95 26571538 = iter 95 239143841 := by
  decide +kernel
/-- Cell 5 at j = 1441: u = 3 + 1441*64 = 92227, B = 53122834, arrivals 75/186. -/
theorem cell5_arrivals :
    iter 75 53122834 = 1 ∧ iter 186 478105505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53122834 ↔ P 478105505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 53122834 ≠ iter k 478105505 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1441: u = 99 + 1441*128 = 184547, B = 106299154, arrivals 76/122. -/
theorem cell6_arrivals :
    iter 76 106299154 = 1 ∧ iter 122 956692385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106299154 ↔ P 956692385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 121, value 2. -/
theorem cell6_meet : iter 121 106299154 = iter 121 956692385 := by
  decide +kernel
/-- Cell 7 at j = 1441: u = 35 + 1441*256 = 368931, B = 212504338, arrivals 104/104. -/
theorem cell7_arrivals :
    iter 104 212504338 = 1 ∧ iter 104 1912539041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212504338 ↔ P 1912539041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 31911644. -/
theorem cell7_meet : iter 17 212504338 = iter 17 1912539041 := by
  decide +kernel
/-- Cell 8 at j = 1441: u = 419 + 1441*512 = 738211, B = 425209618, arrivals 116/116. -/
theorem cell8_arrivals :
    iter 116 425209618 = 1 ∧ iter 116 3826886561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425209618 ↔ P 3826886561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 53876360. -/
theorem cell8_meet : iter 22 425209618 = iter 22 3826886561 := by
  decide +kernel
/-- Cell 9 at j = 1441: u = 675 + 1441*1024 = 1476259, B = 850325266, arrivals 101/163. -/
theorem cell9_arrivals :
    iter 101 850325266 = 1 ∧ iter 163 7652927393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 850325266 ↔ P 7652927393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 162, value 2. -/
theorem cell9_meet : iter 162 850325266 = iter 162 7652927393 := by
  decide +kernel
/-- Cell 10 at j = 1441: u = 163 + 1441*2048 = 2951331, B = 1699966738, arrivals 80/172. -/
theorem cell10_arrivals :
    iter 80 1699966738 = 1 ∧ iter 172 15299700641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1699966738 ↔ P 15299700641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 171, value 2. -/
theorem cell10_meet : iter 171 1699966738 = iter 171 15299700641 := by
  decide +kernel
/-- Cell 11 at j = 1441: u = 1187 + 1441*4096 = 5903523, B = 3400429330, arrivals 138/138. -/
theorem cell11_arrivals :
    iter 138 3400429330 = 1 ∧ iter 138 30603863969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3400429330 ↔ P 30603863969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 93, value 27389. -/
theorem cell11_meet : iter 93 3400429330 = iter 93 30603863969 := by
  decide +kernel
/-- Cell 12 at j = 1441: u = 7331 + 1441*8192 = 11812003, B = 6803713810, arrivals 166/204. -/
theorem cell12_arrivals :
    iter 166 6803713810 = 1 ∧ iter 204 61233424289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6803713810 ↔ P 61233424289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 203, value 2. -/
theorem cell12_meet : iter 203 6803713810 = iter 203 61233424289 := by
  decide +kernel
/-- Cell 13 at j = 1441: u = 3235 + 1441*16384 = 23612579, B = 13600845586, arrivals 105/105. -/
theorem cell13_arrivals :
    iter 105 13600845586 = 1 ∧ iter 105 122407610273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13600845586 ↔ P 122407610273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 27293942. -/
theorem cell13_meet : iter 47 13600845586 = iter 47 122407610273 := by
  decide +kernel
/-- Cell 14 at j = 1441: u = 11427 + 1441*32768 = 47230115, B = 27204546322, arrivals 214/214. -/
theorem cell14_arrivals :
    iter 214 27204546322 = 1 ∧ iter 214 244840916897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27204546322 ↔ P 244840916897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 93, value 24347. -/
theorem cell14_meet : iter 93 27204546322 = iter 93 244840916897 := by
  decide +kernel
/-- Cell 16 at j = 1441: u = 27811 + 1441*131072 = 188902563, B = 108807876370, arrivals 124/216. -/
theorem cell16_arrivals :
    iter 124 108807876370 = 1 ∧ iter 216 979270887329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108807876370 ↔ P 979270887329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 215, value 2. -/
theorem cell16_meet : iter 215 108807876370 = iter 215 979270887329 := by
  decide +kernel
/-- Cell 17 at j = 1441: u = 224419 + 1441*262144 = 377973923, B = 217712979730, arrivals 109/217. -/
theorem cell17_arrivals :
    iter 109 217712979730 = 1 ∧ iter 217 1959416817569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217712979730 ↔ P 1959416817569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 216, value 2. -/
theorem cell17_meet : iter 216 217712979730 = iter 216 1959416817569 := by
  decide +kernel
/-- Cell 18 at j = 1441: u = 93347 + 1441*524288 = 755592355, B = 435221196562, arrivals 218/245. -/
theorem cell18_arrivals :
    iter 218 435221196562 = 1 ∧ iter 245 3916990769057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435221196562 ↔ P 3916990769057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 435221196562 ≠ iter k 3916990769057 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1441: u = 409824419 + 1441*452984832 = 653160967331, B = 376220717182738, arrivals 215/147. -/
theorem cell28_arrivals :
    iter 215 376220717182738 = 1 ∧ iter 147 3385986454644641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376220717182738 ↔ P 3385986454644641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 214, value 2. -/
theorem cell28_meet : iter 214 376220717182738 = iter 214 3385986454644641 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1441: [0, 5, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1660114 ≠ iter k 14941025 ∧
    iter k 53122834 ≠ iter k 478105505 ∧
    iter k 435221196562 ≠ iter k 3916990769057 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1441

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2906.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2906, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2906 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2906.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2906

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










/-- Cell 0 at j = 2906: u = 0 + 2906*2 = 5812, B = 3347794, arrivals 125/109. -/
theorem cell0_arrivals :
    iter 125 3347794 = 1 ∧ iter 109 30130145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3347794 ↔ P 30130145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 3347794 = iter 124 30130145 := by
  decide +kernel
/-- Cell 1 at j = 2906: u = 1 + 2906*4 = 11625, B = 6696082, arrivals 107/94. -/
theorem cell1_arrivals :
    iter 107 6696082 = 1 ∧ iter 94 60264737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6696082 ↔ P 60264737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6696082 ≠ iter k 60264737 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2906: u = 7 + 2906*8 = 23255, B = 13394962, arrivals 92/203. -/
theorem cell2_arrivals :
    iter 92 13394962 = 1 ∧ iter 203 120554657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13394962 ↔ P 120554657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13394962 ≠ iter k 120554657 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2906: u = 11 + 2906*16 = 46507, B = 26788114, arrivals 185/120. -/
theorem cell3_arrivals :
    iter 185 26788114 = 1 ∧ iter 120 241093025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26788114 ↔ P 241093025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26788114 ≠ iter k 241093025 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2906: u = 19 + 2906*32 = 93011, B = 53574418, arrivals 110/167. -/
theorem cell4_arrivals :
    iter 110 53574418 = 1 ∧ iter 167 482169761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53574418 ↔ P 482169761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 53574418 ≠ iter k 482169761 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2906: u = 3 + 2906*64 = 185987, B = 107128594, arrivals 206/114. -/
theorem cell5_arrivals :
    iter 206 107128594 = 1 ∧ iter 114 964157345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107128594 ↔ P 964157345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 205, value 2. -/
theorem cell5_meet : iter 205 107128594 = iter 205 964157345 := by
  decide +kernel
/-- Cell 6 at j = 2906: u = 99 + 2906*128 = 372067, B = 214310674, arrivals 207/207. -/
theorem cell6_arrivals :
    iter 207 214310674 = 1 ∧ iter 207 1928796065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214310674 ↔ P 1928796065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 66, value 145316. -/
theorem cell6_meet : iter 66 214310674 = iter 66 1928796065 := by
  decide +kernel
/-- Cell 7 at j = 2906: u = 35 + 2906*256 = 743971, B = 428527378, arrivals 170/208. -/
theorem cell7_arrivals :
    iter 170 428527378 = 1 ∧ iter 208 3856746401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428527378 ↔ P 3856746401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 207, value 2. -/
theorem cell7_meet : iter 207 428527378 = iter 207 3856746401 := by
  decide +kernel
/-- Cell 8 at j = 2906: u = 419 + 2906*512 = 1488291, B = 857255698, arrivals 171/171. -/
theorem cell8_arrivals :
    iter 171 857255698 = 1 ∧ iter 171 7715301281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 857255698 ↔ P 7715301281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 488785205. -/
theorem cell8_meet : iter 23 857255698 = iter 23 7715301281 := by
  decide +kernel
/-- Cell 9 at j = 2906: u = 675 + 2906*1024 = 2976419, B = 1714417426, arrivals 191/191. -/
theorem cell9_arrivals :
    iter 191 1714417426 = 1 ∧ iter 191 15429756833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1714417426 ↔ P 15429756833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 185, value 20. -/
theorem cell9_meet : iter 185 1714417426 = iter 185 15429756833 := by
  decide +kernel
/-- Cell 10 at j = 2906: u = 163 + 2906*2048 = 5951651, B = 3428151058, arrivals 119/119. -/
theorem cell10_arrivals :
    iter 119 3428151058 = 1 ∧ iter 119 30853359521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3428151058 ↔ P 30853359521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 96, value 1154. -/
theorem cell10_meet : iter 96 3428151058 = iter 96 30853359521 := by
  decide +kernel
/-- Cell 11 at j = 2906: u = 1187 + 2906*4096 = 11904163, B = 6856797970, arrivals 212/139. -/
theorem cell11_arrivals :
    iter 212 6856797970 = 1 ∧ iter 139 61711181729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6856797970 ↔ P 61711181729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6856797970 ≠ iter k 61711181729 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2906: u = 7331 + 2906*8192 = 23813283, B = 13716451090, arrivals 121/202. -/
theorem cell12_arrivals :
    iter 121 13716451090 = 1 ∧ iter 202 123448059809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13716451090 ↔ P 123448059809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13716451090 ≠ iter k 123448059809 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2906: u = 3235 + 2906*16384 = 47615139, B = 27426320146, arrivals 176/176. -/
theorem cell13_arrivals :
    iter 176 27426320146 = 1 ∧ iter 176 246836881313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27426320146 ↔ P 246836881313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 89, value 14546. -/
theorem cell13_meet : iter 89 27426320146 = iter 89 246836881313 := by
  decide +kernel
/-- Cell 14 at j = 2906: u = 11427 + 2906*32768 = 95235235, B = 54855495442, arrivals 272/272. -/
theorem cell14_arrivals :
    iter 272 54855495442 = 1 ∧ iter 272 493699458977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54855495442 ↔ P 493699458977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 53, value 139323863. -/
theorem cell14_meet : iter 53 54855495442 = iter 53 493699458977 := by
  decide +kernel
/-- Cell 16 at j = 2906: u = 27811 + 2906*131072 = 380923043, B = 219411672850, arrivals 179/179. -/
theorem cell16_arrivals :
    iter 179 219411672850 = 1 ∧ iter 179 1974705055649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219411672850 ↔ P 1974705055649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 92, value 14546. -/
theorem cell16_meet : iter 92 219411672850 = iter 92 1974705055649 := by
  decide +kernel
/-- Cell 17 at j = 2906: u = 224419 + 2906*262144 = 762014883, B = 438920572690, arrivals 134/134. -/
theorem cell17_arrivals :
    iter 134 438920572690 = 1 ∧ iter 134 3950285154209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438920572690 ↔ P 3950285154209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 101, value 41429. -/
theorem cell17_meet : iter 101 438920572690 = iter 101 3950285154209 := by
  decide +kernel
/-- Cell 18 at j = 2906: u = 93347 + 2906*524288 = 1523674275, B = 877636382482, arrivals 208/181. -/
theorem cell18_arrivals :
    iter 208 877636382482 = 1 ∧ iter 181 7898727442337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 877636382482 ↔ P 7898727442337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 877636382482 ≠ iter k 7898727442337 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2906: u = 409824419 + 2906*452984832 = 1316783746211, B = 758467437817618, arrivals 213/213. -/
theorem cell28_arrivals :
    iter 213 758467437817618 = 1 ∧ iter 213 6826206940358561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 758467437817618 ↔ P 6826206940358561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 178, value 641. -/
theorem cell28_meet : iter 178 758467437817618 = iter 178 6826206940358561 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2906: [1, 2, 3, 4, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6696082 ≠ iter k 60264737 ∧
    iter k 13394962 ≠ iter k 120554657 ∧
    iter k 26788114 ≠ iter k 241093025 ∧
    iter k 53574418 ≠ iter k 482169761 ∧
    iter k 6856797970 ≠ iter k 61711181729 ∧
    iter k 13716451090 ≠ iter k 123448059809 ∧
    iter k 877636382482 ≠ iter k 7898727442337 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2906

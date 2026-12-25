set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2337.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2337, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2337 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2337.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2337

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










/-- Cell 0 at j = 2337: u = 0 + 2337*2 = 4674, B = 2692306, arrivals 66/96. -/
theorem cell0_arrivals :
    iter 66 2692306 = 1 ∧ iter 96 24230753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2692306 ↔ P 24230753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 95, value 2. -/
theorem cell0_meet : iter 95 2692306 = iter 95 24230753 := by
  decide +kernel
/-- Cell 1 at j = 2337: u = 1 + 2337*4 = 9349, B = 5385106, arrivals 124/132. -/
theorem cell1_arrivals :
    iter 124 5385106 = 1 ∧ iter 132 48465953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5385106 ↔ P 48465953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 131, value 2. -/
theorem cell1_meet : iter 131 5385106 = iter 131 48465953 := by
  decide +kernel
/-- Cell 2 at j = 2337: u = 7 + 2337*8 = 18703, B = 10773010, arrivals 68/179. -/
theorem cell2_arrivals :
    iter 68 10773010 = 1 ∧ iter 179 96957089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10773010 ↔ P 96957089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10773010 ≠ iter k 96957089 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2337: u = 11 + 2337*16 = 37403, B = 21544210, arrivals 99/99. -/
theorem cell3_arrivals :
    iter 99 21544210 = 1 ∧ iter 99 193897889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21544210 ↔ P 193897889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 37, value 4919132. -/
theorem cell3_meet : iter 37 21544210 = iter 37 193897889 := by
  decide +kernel
/-- Cell 4 at j = 2337: u = 19 + 2337*32 = 74803, B = 43086610, arrivals 173/173. -/
theorem cell4_arrivals :
    iter 173 43086610 = 1 ∧ iter 173 387779489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43086610 ↔ P 387779489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 25, value 2047241. -/
theorem cell4_meet : iter 25 43086610 = iter 25 387779489 := by
  decide +kernel
/-- Cell 5 at j = 2337: u = 3 + 2337*64 = 149571, B = 86152978, arrivals 98/98. -/
theorem cell5_arrivals :
    iter 98 86152978 = 1 ∧ iter 98 775376801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86152978 ↔ P 775376801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 45, value 691562. -/
theorem cell5_meet : iter 45 86152978 = iter 45 775376801 := by
  decide +kernel
/-- Cell 6 at j = 2337: u = 99 + 2337*128 = 299235, B = 172359442, arrivals 175/156. -/
theorem cell6_arrivals :
    iter 175 172359442 = 1 ∧ iter 156 1551234977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172359442 ↔ P 1551234977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 172359442 ≠ iter k 1551234977 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2337: u = 35 + 2337*256 = 598307, B = 344624914, arrivals 103/103. -/
theorem cell7_arrivals :
    iter 103 344624914 = 1 ∧ iter 103 3101624225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344624914 ↔ P 3101624225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 51752108. -/
theorem cell7_meet : iter 17 344624914 = iter 17 3101624225 := by
  decide +kernel
/-- Cell 8 at j = 2337: u = 419 + 2337*512 = 1196963, B = 689450770, arrivals 177/177. -/
theorem cell8_arrivals :
    iter 177 689450770 = 1 ∧ iter 177 6205056929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 689450770 ↔ P 6205056929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 87357143. -/
theorem cell8_meet : iter 22 689450770 = iter 22 6205056929 := by
  decide +kernel
/-- Cell 9 at j = 2337: u = 675 + 2337*1024 = 2393763, B = 1378807570, arrivals 105/178. -/
theorem cell9_arrivals :
    iter 105 1378807570 = 1 ∧ iter 178 12409268129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1378807570 ↔ P 12409268129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1378807570 ≠ iter k 12409268129 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2337: u = 163 + 2337*2048 = 4786339, B = 2756931346, arrivals 179/171. -/
theorem cell10_arrivals :
    iter 179 2756931346 = 1 ∧ iter 171 24812382113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2756931346 ↔ P 24812382113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 178, value 2. -/
theorem cell10_meet : iter 178 2756931346 = iter 178 24812382113 := by
  decide +kernel
/-- Cell 11 at j = 2337: u = 1187 + 2337*4096 = 9573539, B = 5514358546, arrivals 142/218. -/
theorem cell11_arrivals :
    iter 142 5514358546 = 1 ∧ iter 218 49629226913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5514358546 ↔ P 49629226913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 217, value 2. -/
theorem cell11_meet : iter 217 5514358546 = iter 217 49629226913 := by
  decide +kernel
/-- Cell 12 at j = 2337: u = 7331 + 2337*8192 = 19152035, B = 11031572242, arrivals 78/189. -/
theorem cell12_arrivals :
    iter 78 11031572242 = 1 ∧ iter 189 99284150177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11031572242 ↔ P 99284150177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11031572242 ≠ iter k 99284150177 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2337: u = 3235 + 2337*16384 = 38292643, B = 22056562450, arrivals 144/109. -/
theorem cell13_arrivals :
    iter 144 22056562450 = 1 ∧ iter 109 198509062049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22056562450 ↔ P 198509062049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22056562450 ≠ iter k 198509062049 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2337: u = 11427 + 2337*32768 = 76590243, B = 44115980050, arrivals 221/183. -/
theorem cell14_arrivals :
    iter 221 44115980050 = 1 ∧ iter 183 397043820449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44115980050 ↔ P 397043820449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 220, value 2. -/
theorem cell14_meet : iter 220 44115980050 = iter 220 397043820449 := by
  decide +kernel
/-- Cell 16 at j = 2337: u = 27811 + 2337*131072 = 306343075, B = 176453611282, arrivals 223/147. -/
theorem cell16_arrivals :
    iter 223 176453611282 = 1 ∧ iter 147 1588082501537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176453611282 ↔ P 1588082501537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 222, value 2. -/
theorem cell16_meet : iter 222 176453611282 = iter 222 1588082501537 := by
  decide +kernel
/-- Cell 17 at j = 2337: u = 224419 + 2337*262144 = 612854947, B = 353004449554, arrivals 186/110. -/
theorem cell17_arrivals :
    iter 186 353004449554 = 1 ∧ iter 110 3177040045985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353004449554 ↔ P 3177040045985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 185, value 2. -/
theorem cell17_meet : iter 185 353004449554 = iter 185 3177040045985 := by
  decide +kernel
/-- Cell 18 at j = 2337: u = 93347 + 2337*524288 = 1225354403, B = 705804136210, arrivals 233/187. -/
theorem cell18_arrivals :
    iter 233 705804136210 = 1 ∧ iter 187 6352237225889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 705804136210 ↔ P 6352237225889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 232, value 2. -/
theorem cell18_meet : iter 232 705804136210 = iter 232 6352237225889 := by
  decide +kernel
/-- Cell 28 at j = 2337: u = 409824419 + 2337*452984832 = 1059035376803, B = 610004377038610, arrivals 168/173. -/
theorem cell28_arrivals :
    iter 168 610004377038610 = 1 ∧ iter 173 5490039393347489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610004377038610 ↔ P 5490039393347489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 610004377038610 ≠ iter k 5490039393347489 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2337: [2, 6, 9, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10773010 ≠ iter k 96957089 ∧
    iter k 172359442 ≠ iter k 1551234977 ∧
    iter k 1378807570 ≠ iter k 12409268129 ∧
    iter k 11031572242 ≠ iter k 99284150177 ∧
    iter k 22056562450 ≠ iter k 198509062049 ∧
    iter k 610004377038610 ≠ iter k 5490039393347489 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2337

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1442.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1442, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1442 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1442.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1442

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










/-- Cell 0 at j = 1442: u = 0 + 1442*2 = 2884, B = 1661266, arrivals 116/124. -/
theorem cell0_arrivals :
    iter 116 1661266 = 1 ∧ iter 124 14951393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1661266 ↔ P 14951393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 123, value 2. -/
theorem cell0_meet : iter 123 1661266 = iter 123 14951393 := by
  decide +kernel
/-- Cell 1 at j = 1442: u = 1 + 1442*4 = 5769, B = 3323026, arrivals 117/155. -/
theorem cell1_arrivals :
    iter 117 3323026 = 1 ∧ iter 155 29907233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3323026 ↔ P 29907233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 154, value 2. -/
theorem cell1_meet : iter 154 3323026 = iter 154 29907233 := by
  decide +kernel
/-- Cell 2 at j = 1442: u = 7 + 1442*8 = 11543, B = 6648850, arrivals 118/80. -/
theorem cell2_arrivals :
    iter 118 6648850 = 1 ∧ iter 80 59839649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6648850 ↔ P 59839649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 117, value 2. -/
theorem cell2_meet : iter 117 6648850 = iter 117 59839649 := by
  decide +kernel
/-- Cell 3 at j = 1442: u = 11 + 1442*16 = 23083, B = 13295890, arrivals 95/95. -/
theorem cell3_arrivals :
    iter 95 13295890 = 1 ∧ iter 95 119663009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13295890 ↔ P 119663009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 25, value 5685734. -/
theorem cell3_meet : iter 25 13295890 = iter 25 119663009 := by
  decide +kernel
/-- Cell 4 at j = 1442: u = 19 + 1442*32 = 46163, B = 26589970, arrivals 158/180. -/
theorem cell4_arrivals :
    iter 158 26589970 = 1 ∧ iter 180 239309729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26589970 ↔ P 239309729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 179, value 2. -/
theorem cell4_meet : iter 179 26589970 = iter 179 239309729 := by
  decide +kernel
/-- Cell 5 at j = 1442: u = 3 + 1442*64 = 92291, B = 53159698, arrivals 75/129. -/
theorem cell5_arrivals :
    iter 75 53159698 = 1 ∧ iter 129 478437281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53159698 ↔ P 478437281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 128, value 2. -/
theorem cell5_meet : iter 128 53159698 = iter 128 478437281 := by
  decide +kernel
/-- Cell 6 at j = 1442: u = 99 + 1442*128 = 184675, B = 106372882, arrivals 103/179. -/
theorem cell6_arrivals :
    iter 103 106372882 = 1 ∧ iter 179 957355937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106372882 ↔ P 957355937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 178, value 2. -/
theorem cell6_meet : iter 178 106372882 = iter 178 957355937 := by
  decide +kernel
/-- Cell 7 at j = 1442: u = 35 + 1442*256 = 369187, B = 212651794, arrivals 99/85. -/
theorem cell7_arrivals :
    iter 99 212651794 = 1 ∧ iter 85 1913866145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212651794 ↔ P 1913866145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 98, value 2. -/
theorem cell7_meet : iter 98 212651794 = iter 98 1913866145 := by
  decide +kernel
/-- Cell 8 at j = 1442: u = 419 + 1442*512 = 738723, B = 425504530, arrivals 170/170. -/
theorem cell8_arrivals :
    iter 170 425504530 = 1 ∧ iter 170 3829540769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425504530 ↔ P 3829540769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 53, value 120080. -/
theorem cell8_meet : iter 53 425504530 = iter 53 3829540769 := by
  decide +kernel
/-- Cell 9 at j = 1442: u = 675 + 1442*1024 = 1477283, B = 850915090, arrivals 171/171. -/
theorem cell9_arrivals :
    iter 171 850915090 = 1 ∧ iter 171 7658235809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 850915090 ↔ P 7658235809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 17056757. -/
theorem cell9_meet : iter 31 850915090 = iter 31 7658235809 := by
  decide +kernel
/-- Cell 10 at j = 1442: u = 163 + 1442*2048 = 2953379, B = 1701146386, arrivals 88/210. -/
theorem cell10_arrivals :
    iter 88 1701146386 = 1 ∧ iter 210 15310317473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1701146386 ↔ P 15310317473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 209, value 2. -/
theorem cell10_meet : iter 209 1701146386 = iter 209 15310317473 := by
  decide +kernel
/-- Cell 11 at j = 1442: u = 1187 + 1442*4096 = 5907619, B = 3402788626, arrivals 103/203. -/
theorem cell11_arrivals :
    iter 103 3402788626 = 1 ∧ iter 203 30625097633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3402788626 ↔ P 30625097633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 202, value 2. -/
theorem cell11_meet : iter 202 3402788626 = iter 202 30625097633 := by
  decide +kernel
/-- Cell 12 at j = 1442: u = 7331 + 1442*8192 = 11820195, B = 6808432402, arrivals 136/177. -/
theorem cell12_arrivals :
    iter 136 6808432402 = 1 ∧ iter 177 61275891617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6808432402 ↔ P 61275891617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6808432402 ≠ iter k 61275891617 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1442: u = 3235 + 1442*16384 = 23628963, B = 13610282770, arrivals 105/189. -/
theorem cell13_arrivals :
    iter 105 13610282770 = 1 ∧ iter 189 122492544929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13610282770 ↔ P 122492544929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 188, value 2. -/
theorem cell13_meet : iter 188 13610282770 = iter 188 122492544929 := by
  decide +kernel
/-- Cell 14 at j = 1442: u = 11427 + 1442*32768 = 47262883, B = 27223420690, arrivals 122/195. -/
theorem cell14_arrivals :
    iter 122 27223420690 = 1 ∧ iter 195 245010786209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27223420690 ↔ P 245010786209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 27223420690 ≠ iter k 245010786209 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1442: u = 27811 + 1442*131072 = 189033635, B = 108883373842, arrivals 281/124. -/
theorem cell16_arrivals :
    iter 281 108883373842 = 1 ∧ iter 124 979950364577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108883373842 ↔ P 979950364577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 108883373842 ≠ iter k 979950364577 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1442: u = 224419 + 1442*262144 = 378236067, B = 217863974674, arrivals 209/160. -/
theorem cell17_arrivals :
    iter 209 217863974674 = 1 ∧ iter 160 1960775772065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217863974674 ↔ P 1960775772065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 217863974674 ≠ iter k 1960775772065 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1442: u = 93347 + 1442*524288 = 756116643, B = 435523186450, arrivals 153/142. -/
theorem cell18_arrivals :
    iter 153 435523186450 = 1 ∧ iter 142 3919708678049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435523186450 ↔ P 3919708678049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 435523186450 ≠ iter k 3919708678049 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1442: u = 409824419 + 1442*452984832 = 653613952163, B = 376481636445970, arrivals 215/188. -/
theorem cell28_arrivals :
    iter 215 376481636445970 = 1 ∧ iter 188 3388334728013729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376481636445970 ↔ P 3388334728013729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 376481636445970 ≠ iter k 3388334728013729 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1442: [12, 14, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6808432402 ≠ iter k 61275891617 ∧
    iter k 27223420690 ≠ iter k 245010786209 ∧
    iter k 108883373842 ≠ iter k 979950364577 ∧
    iter k 217863974674 ≠ iter k 1960775772065 ∧
    iter k 435523186450 ≠ iter k 3919708678049 ∧
    iter k 376481636445970 ≠ iter k 3388334728013729 :=
  ⟨cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1442

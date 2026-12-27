set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1600.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1600, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1600 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1600.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1600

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










/-- Cell 0 at j = 1600: u = 0 + 1600*2 = 3200, B = 1843282, arrivals 94/108. -/
theorem cell0_arrivals :
    iter 94 1843282 = 1 ∧ iter 108 16589537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1843282 ↔ P 16589537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 107, value 2. -/
theorem cell0_meet : iter 107 1843282 = iter 107 16589537 := by
  decide +kernel
/-- Cell 1 at j = 1600: u = 1 + 1600*4 = 6401, B = 3687058, arrivals 109/60. -/
theorem cell1_arrivals :
    iter 109 3687058 = 1 ∧ iter 60 33183521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3687058 ↔ P 33183521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3687058 ≠ iter k 33183521 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1600: u = 7 + 1600*8 = 12807, B = 7376914, arrivals 134/126. -/
theorem cell2_arrivals :
    iter 134 7376914 = 1 ∧ iter 126 66392225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7376914 ↔ P 66392225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 133, value 2. -/
theorem cell2_meet : iter 133 7376914 = iter 133 66392225 := by
  decide +kernel
/-- Cell 3 at j = 1600: u = 11 + 1600*16 = 25611, B = 14752018, arrivals 111/135. -/
theorem cell3_arrivals :
    iter 111 14752018 = 1 ∧ iter 135 132768161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14752018 ↔ P 132768161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 134, value 2. -/
theorem cell3_meet : iter 134 14752018 = iter 134 132768161 := by
  decide +kernel
/-- Cell 4 at j = 1600: u = 19 + 1600*32 = 51219, B = 29502226, arrivals 117/128. -/
theorem cell4_arrivals :
    iter 117 29502226 = 1 ∧ iter 128 265520033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29502226 ↔ P 265520033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 29502226 ≠ iter k 265520033 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1600: u = 3 + 1600*64 = 102403, B = 58984210, arrivals 99/99. -/
theorem cell5_arrivals :
    iter 99 58984210 = 1 ∧ iter 99 530857889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58984210 ↔ P 530857889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 6643217. -/
theorem cell5_meet : iter 19 58984210 = iter 19 530857889 := by
  decide +kernel
/-- Cell 6 at j = 1600: u = 99 + 1600*128 = 204899, B = 118021906, arrivals 176/100. -/
theorem cell6_arrivals :
    iter 176 118021906 = 1 ∧ iter 100 1062197153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118021906 ↔ P 1062197153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 175, value 2. -/
theorem cell6_meet : iter 175 118021906 = iter 175 1062197153 := by
  decide +kernel
/-- Cell 7 at j = 1600: u = 35 + 1600*256 = 409635, B = 235949842, arrivals 242/242. -/
theorem cell7_arrivals :
    iter 242 235949842 = 1 ∧ iter 242 2123548577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235949842 ↔ P 2123548577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 23621627. -/
theorem cell7_meet : iter 16 235949842 = iter 16 2123548577 := by
  decide +kernel
/-- Cell 8 at j = 1600: u = 419 + 1600*512 = 819619, B = 472100626, arrivals 140/140. -/
theorem cell8_arrivals :
    iter 140 472100626 = 1 ∧ iter 140 4248905633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472100626 ↔ P 4248905633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 35447528. -/
theorem cell8_meet : iter 18 472100626 = iter 18 4248905633 := by
  decide +kernel
/-- Cell 9 at j = 1600: u = 675 + 1600*1024 = 1639075, B = 944107282, arrivals 187/187. -/
theorem cell9_arrivals :
    iter 187 944107282 = 1 ∧ iter 187 8496965537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 944107282 ↔ P 8496965537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 50, value 236828. -/
theorem cell9_meet : iter 50 944107282 = iter 50 8496965537 := by
  decide +kernel
/-- Cell 10 at j = 1600: u = 163 + 1600*2048 = 3276963, B = 1887530770, arrivals 199/226. -/
theorem cell10_arrivals :
    iter 199 1887530770 = 1 ∧ iter 226 16987776929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1887530770 ↔ P 16987776929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1887530770 ≠ iter k 16987776929 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1600: u = 1187 + 1600*4096 = 6554787, B = 3775557394, arrivals 143/119. -/
theorem cell11_arrivals :
    iter 143 3775557394 = 1 ∧ iter 119 33980016545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3775557394 ↔ P 33980016545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 142, value 2. -/
theorem cell11_meet : iter 142 3775557394 = iter 142 33980016545 := by
  decide +kernel
/-- Cell 12 at j = 1600: u = 7331 + 1600*8192 = 13114531, B = 7553969938, arrivals 71/209. -/
theorem cell12_arrivals :
    iter 71 7553969938 = 1 ∧ iter 209 67985729441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7553969938 ↔ P 67985729441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 208, value 2. -/
theorem cell12_meet : iter 208 7553969938 = iter 208 67985729441 := by
  decide +kernel
/-- Cell 13 at j = 1600: u = 3235 + 1600*16384 = 26217635, B = 15101357842, arrivals 99/137. -/
theorem cell13_arrivals :
    iter 99 15101357842 = 1 ∧ iter 137 135912220577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15101357842 ↔ P 135912220577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 136, value 2. -/
theorem cell13_meet : iter 136 15101357842 = iter 136 135912220577 := by
  decide +kernel
/-- Cell 14 at j = 1600: u = 11427 + 1600*32768 = 52440227, B = 30205570834, arrivals 154/108. -/
theorem cell14_arrivals :
    iter 154 30205570834 = 1 ∧ iter 108 271850137505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30205570834 ↔ P 271850137505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 153, value 2. -/
theorem cell14_meet : iter 153 30205570834 = iter 153 271850137505 := by
  decide +kernel
/-- Cell 16 at j = 1600: u = 27811 + 1600*131072 = 209743011, B = 120811974418, arrivals 156/156. -/
theorem cell16_arrivals :
    iter 156 120811974418 = 1 ∧ iter 156 1087307769761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120811974418 ↔ P 1087307769761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 74, value 8639687. -/
theorem cell16_meet : iter 74 120811974418 = iter 74 1087307769761 := by
  decide +kernel
/-- Cell 17 at j = 1600: u = 224419 + 1600*262144 = 419654819, B = 241721175826, arrivals 187/141. -/
theorem cell17_arrivals :
    iter 187 241721175826 = 1 ∧ iter 141 2175490582433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241721175826 ↔ P 2175490582433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 186, value 2. -/
theorem cell17_meet : iter 186 241721175826 = iter 186 2175490582433 := by
  decide +kernel
/-- Cell 18 at j = 1600: u = 93347 + 1600*524288 = 838954147, B = 483237588754, arrivals 126/126. -/
theorem cell18_arrivals :
    iter 126 483237588754 = 1 ∧ iter 126 4349138298785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483237588754 ↔ P 4349138298785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 114, value 452. -/
theorem cell18_meet : iter 114 483237588754 = iter 114 4349138298785 := by
  decide +kernel
/-- Cell 28 at j = 1600: u = 409824419 + 1600*452984832 = 725185555619, B = 417706880036626, arrivals 212/231. -/
theorem cell28_arrivals :
    iter 212 417706880036626 = 1 ∧ iter 231 3759361920329633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417706880036626 ↔ P 3759361920329633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 417706880036626 ≠ iter k 3759361920329633 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 1600: [1, 4, 10, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3687058 ≠ iter k 33183521 ∧
    iter k 29502226 ≠ iter k 265520033 ∧
    iter k 1887530770 ≠ iter k 16987776929 ∧
    iter k 417706880036626 ≠ iter k 3759361920329633 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell10_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1600

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1859.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1859, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1859 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1859.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1859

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










/-- Cell 0 at j = 1859: u = 0 + 1859*2 = 3718, B = 2141650, arrivals 110/99. -/
theorem cell0_arrivals :
    iter 110 2141650 = 1 ∧ iter 99 19274849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2141650 ↔ P 19274849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2141650 ≠ iter k 19274849 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1859: u = 1 + 1859*4 = 7437, B = 4283794, arrivals 100/100. -/
theorem cell1_arrivals :
    iter 100 4283794 = 1 ∧ iter 100 38554145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4283794 ↔ P 38554145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 65, value 1937. -/
theorem cell1_meet : iter 65 4283794 = iter 65 38554145 := by
  decide +kernel
/-- Cell 2 at j = 1859: u = 7 + 1859*8 = 14879, B = 8570386, arrivals 85/139. -/
theorem cell2_arrivals :
    iter 85 8570386 = 1 ∧ iter 139 77133473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8570386 ↔ P 77133473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 138, value 2. -/
theorem cell2_meet : iter 138 8570386 = iter 138 77133473 := by
  decide +kernel
/-- Cell 3 at j = 1859: u = 11 + 1859*16 = 29755, B = 17138962, arrivals 94/102. -/
theorem cell3_arrivals :
    iter 94 17138962 = 1 ∧ iter 102 154250657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17138962 ↔ P 154250657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 101, value 2. -/
theorem cell3_meet : iter 101 17138962 = iter 101 154250657 := by
  decide +kernel
/-- Cell 4 at j = 1859: u = 19 + 1859*32 = 59507, B = 34276114, arrivals 141/103. -/
theorem cell4_arrivals :
    iter 141 34276114 = 1 ∧ iter 103 308485025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34276114 ↔ P 308485025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 140, value 2. -/
theorem cell4_meet : iter 140 34276114 = iter 140 308485025 := by
  decide +kernel
/-- Cell 5 at j = 1859: u = 3 + 1859*64 = 118979, B = 68531986, arrivals 172/72. -/
theorem cell5_arrivals :
    iter 172 68531986 = 1 ∧ iter 72 616787873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68531986 ↔ P 616787873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 171, value 2. -/
theorem cell5_meet : iter 171 68531986 = iter 171 616787873 := by
  decide +kernel
/-- Cell 6 at j = 1859: u = 99 + 1859*128 = 238051, B = 137117458, arrivals 143/200. -/
theorem cell6_arrivals :
    iter 143 137117458 = 1 ∧ iter 200 1234057121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137117458 ↔ P 1234057121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 137117458 ≠ iter k 1234057121 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1859: u = 35 + 1859*256 = 475939, B = 274140946, arrivals 144/128. -/
theorem cell7_arrivals :
    iter 144 274140946 = 1 ∧ iter 128 2467268513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274140946 ↔ P 2467268513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 143, value 2. -/
theorem cell7_meet : iter 143 274140946 = iter 143 2467268513 := by
  decide +kernel
/-- Cell 8 at j = 1859: u = 419 + 1859*512 = 952227, B = 548482834, arrivals 175/202. -/
theorem cell8_arrivals :
    iter 175 548482834 = 1 ∧ iter 202 4936345505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548482834 ↔ P 4936345505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 548482834 ≠ iter k 4936345505 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1859: u = 675 + 1859*1024 = 1904291, B = 1096871698, arrivals 108/173. -/
theorem cell9_arrivals :
    iter 108 1096871698 = 1 ∧ iter 173 9871845281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1096871698 ↔ P 9871845281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1096871698 ≠ iter k 9871845281 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1859: u = 163 + 1859*2048 = 3807395, B = 2193059602, arrivals 109/147. -/
theorem cell10_arrivals :
    iter 109 2193059602 = 1 ∧ iter 147 19737536417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2193059602 ↔ P 19737536417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 146, value 2. -/
theorem cell10_meet : iter 146 2193059602 = iter 146 19737536417 := by
  decide +kernel
/-- Cell 11 at j = 1859: u = 1187 + 1859*4096 = 7615651, B = 4386615058, arrivals 132/132. -/
theorem cell11_arrivals :
    iter 132 4386615058 = 1 ∧ iter 132 39479535521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4386615058 ↔ P 39479535521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 93, value 105995. -/
theorem cell11_meet : iter 93 4386615058 = iter 93 39479535521 := by
  decide +kernel
/-- Cell 12 at j = 1859: u = 7331 + 1859*8192 = 15236259, B = 8776085266, arrivals 111/149. -/
theorem cell12_arrivals :
    iter 111 8776085266 = 1 ∧ iter 149 78984767393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8776085266 ↔ P 78984767393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 148, value 2. -/
theorem cell12_meet : iter 148 8776085266 = iter 148 78984767393 := by
  decide +kernel
/-- Cell 13 at j = 1859: u = 3235 + 1859*16384 = 30461091, B = 17545588498, arrivals 150/261. -/
theorem cell13_arrivals :
    iter 150 17545588498 = 1 ∧ iter 261 157910296481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17545588498 ↔ P 157910296481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17545588498 ≠ iter k 157910296481 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1859: u = 11427 + 1859*32768 = 60927139, B = 35094032146, arrivals 113/135. -/
theorem cell14_arrivals :
    iter 113 35094032146 = 1 ∧ iter 135 315846289313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35094032146 ↔ P 315846289313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 134, value 2. -/
theorem cell14_meet : iter 134 35094032146 = iter 134 315846289313 := by
  decide +kernel
/-- Cell 16 at j = 1859: u = 27811 + 1859*131072 = 243690659, B = 140365819666, arrivals 191/153. -/
theorem cell16_arrivals :
    iter 191 140365819666 = 1 ∧ iter 153 1263292376993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140365819666 ↔ P 1263292376993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 190, value 2. -/
theorem cell16_meet : iter 190 140365819666 = iter 190 1263292376993 := by
  decide +kernel
/-- Cell 17 at j = 1859: u = 224419 + 1859*262144 = 487550115, B = 280828866322, arrivals 211/154. -/
theorem cell17_arrivals :
    iter 211 280828866322 = 1 ∧ iter 154 2527459796897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280828866322 ↔ P 2527459796897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 280828866322 ≠ iter k 2527459796897 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1859: u = 93347 + 1859*524288 = 974744739, B = 561452969746, arrivals 155/185. -/
theorem cell18_arrivals :
    iter 155 561452969746 = 1 ∧ iter 185 5053076727713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561452969746 ↔ P 5053076727713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 184, value 2. -/
theorem cell18_meet : iter 184 561452969746 = iter 184 5053076727713 := by
  decide +kernel
/-- Cell 28 at j = 1859: u = 409824419 + 1859*452984832 = 842508627107, B = 485284969213714, arrivals 217/217. -/
theorem cell28_arrivals :
    iter 217 485284969213714 = 1 ∧ iter 217 4367564722923425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485284969213714 ↔ P 4367564722923425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 94, value 24127508. -/
theorem cell28_meet : iter 94 485284969213714 = iter 94 4367564722923425 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1859: [0, 6, 8, 9, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2141650 ≠ iter k 19274849 ∧
    iter k 137117458 ≠ iter k 1234057121 ∧
    iter k 548482834 ≠ iter k 4936345505 ∧
    iter k 1096871698 ≠ iter k 9871845281 ∧
    iter k 17545588498 ≠ iter k 157910296481 ∧
    iter k 280828866322 ≠ iter k 2527459796897 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1859

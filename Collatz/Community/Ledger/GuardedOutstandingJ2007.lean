set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2007.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2007, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2007 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2007.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2007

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










/-- Cell 0 at j = 2007: u = 0 + 2007*2 = 4014, B = 2312146, arrivals 153/88. -/
theorem cell0_arrivals :
    iter 153 2312146 = 1 ∧ iter 88 20809313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2312146 ↔ P 20809313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2312146 ≠ iter k 20809313 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2007: u = 1 + 2007*4 = 8029, B = 4624786, arrivals 127/122. -/
theorem cell1_arrivals :
    iter 127 4624786 = 1 ∧ iter 122 41623073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4624786 ↔ P 41623073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4624786 ≠ iter k 41623073 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2007: u = 7 + 2007*8 = 16063, B = 9252370, arrivals 139/139. -/
theorem cell2_arrivals :
    iter 139 9252370 = 1 ∧ iter 139 83271329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9252370 ↔ P 83271329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 29, value 741863. -/
theorem cell2_meet : iter 29 9252370 = iter 29 83271329 := by
  decide +kernel
/-- Cell 3 at j = 2007: u = 11 + 2007*16 = 32123, B = 18502930, arrivals 94/94. -/
theorem cell3_arrivals :
    iter 94 18502930 = 1 ∧ iter 94 166526369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18502930 ↔ P 166526369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 51, value 62660. -/
theorem cell3_meet : iter 51 18502930 = iter 51 166526369 := by
  decide +kernel
/-- Cell 4 at j = 2007: u = 19 + 2007*32 = 64243, B = 37004050, arrivals 92/149. -/
theorem cell4_arrivals :
    iter 92 37004050 = 1 ∧ iter 149 333036449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37004050 ↔ P 333036449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 37004050 ≠ iter k 333036449 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2007: u = 3 + 2007*64 = 128451, B = 73987858, arrivals 142/77. -/
theorem cell5_arrivals :
    iter 142 73987858 = 1 ∧ iter 77 665890721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73987858 ↔ P 665890721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 73987858 ≠ iter k 665890721 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2007: u = 99 + 2007*128 = 256995, B = 148029202, arrivals 227/113. -/
theorem cell6_arrivals :
    iter 227 148029202 = 1 ∧ iter 113 1332262817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148029202 ↔ P 1332262817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 226, value 2. -/
theorem cell6_meet : iter 226 148029202 = iter 226 1332262817 := by
  decide +kernel
/-- Cell 7 at j = 2007: u = 35 + 2007*256 = 513827, B = 295964434, arrivals 144/79. -/
theorem cell7_arrivals :
    iter 144 295964434 = 1 ∧ iter 79 2663679905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295964434 ↔ P 2663679905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 295964434 ≠ iter k 2663679905 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2007: u = 419 + 2007*512 = 1028003, B = 592129810, arrivals 115/80. -/
theorem cell8_arrivals :
    iter 115 592129810 = 1 ∧ iter 80 5329168289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592129810 ↔ P 5329168289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 592129810 ≠ iter k 5329168289 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2007: u = 675 + 2007*1024 = 2055843, B = 1184165650, arrivals 173/146. -/
theorem cell9_arrivals :
    iter 173 1184165650 = 1 ∧ iter 146 10657490849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1184165650 ↔ P 10657490849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1184165650 ≠ iter k 10657490849 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2007: u = 163 + 2007*2048 = 4110499, B = 2367647506, arrivals 82/201. -/
theorem cell10_arrivals :
    iter 82 2367647506 = 1 ∧ iter 201 21308827553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2367647506 ↔ P 21308827553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2367647506 ≠ iter k 21308827553 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2007: u = 1187 + 2007*4096 = 8221859, B = 4735790866, arrivals 129/221. -/
theorem cell11_arrivals :
    iter 129 4735790866 = 1 ∧ iter 221 42622117793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4735790866 ↔ P 42622117793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 220, value 2. -/
theorem cell11_meet : iter 220 4735790866 = iter 220 42622117793 := by
  decide +kernel
/-- Cell 12 at j = 2007: u = 7331 + 2007*8192 = 16448675, B = 9474436882, arrivals 157/203. -/
theorem cell12_arrivals :
    iter 157 9474436882 = 1 ∧ iter 203 85269931937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9474436882 ↔ P 85269931937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 202, value 2. -/
theorem cell12_meet : iter 202 9474436882 = iter 202 85269931937 := by
  decide +kernel
/-- Cell 13 at j = 2007: u = 3235 + 2007*16384 = 32885923, B = 18942291730, arrivals 120/120. -/
theorem cell13_arrivals :
    iter 120 18942291730 = 1 ∧ iter 120 170480625569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18942291730 ↔ P 170480625569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 48, value 57019592. -/
theorem cell13_meet : iter 48 18942291730 = iter 48 170480625569 := by
  decide +kernel
/-- Cell 14 at j = 2007: u = 11427 + 2007*32768 = 65776803, B = 37887438610, arrivals 224/135. -/
theorem cell14_arrivals :
    iter 224 37887438610 = 1 ∧ iter 135 340986947489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37887438610 ↔ P 340986947489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 37887438610 ≠ iter k 340986947489 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2007: u = 27811 + 2007*131072 = 263089315, B = 151539445522, arrivals 123/123. -/
theorem cell16_arrivals :
    iter 123 151539445522 = 1 ∧ iter 123 1363855009697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151539445522 ↔ P 1363855009697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 78, value 8363. -/
theorem cell16_meet : iter 78 151539445522 = iter 78 1363855009697 := by
  decide +kernel
/-- Cell 17 at j = 2007: u = 224419 + 2007*262144 = 526347427, B = 303176118034, arrivals 162/235. -/
theorem cell17_arrivals :
    iter 162 303176118034 = 1 ∧ iter 235 2728585062305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303176118034 ↔ P 2728585062305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 303176118034 ≠ iter k 2728585062305 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2007: u = 93347 + 2007*524288 = 1052339363, B = 606147473170, arrivals 106/171. -/
theorem cell18_arrivals :
    iter 106 606147473170 = 1 ∧ iter 171 5455327258529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606147473170 ↔ P 5455327258529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 606147473170 ≠ iter k 5455327258529 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2007: u = 409824419 + 2007*452984832 = 909550382243, B = 523901020172050, arrivals 214/214. -/
theorem cell28_arrivals :
    iter 214 523901020172050 = 1 ∧ iter 214 4715109181548449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523901020172050 ↔ P 4715109181548449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 54, value 24641142842. -/
theorem cell28_meet : iter 54 523901020172050 = iter 54 4715109181548449 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 2007: [0, 1, 4, 5, 7, 8, 9, 10, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2312146 ≠ iter k 20809313 ∧
    iter k 4624786 ≠ iter k 41623073 ∧
    iter k 37004050 ≠ iter k 333036449 ∧
    iter k 73987858 ≠ iter k 665890721 ∧
    iter k 295964434 ≠ iter k 2663679905 ∧
    iter k 592129810 ≠ iter k 5329168289 ∧
    iter k 1184165650 ≠ iter k 10657490849 ∧
    iter k 2367647506 ≠ iter k 21308827553 ∧
    iter k 37887438610 ≠ iter k 340986947489 ∧
    iter k 303176118034 ≠ iter k 2728585062305 ∧
    iter k 606147473170 ≠ iter k 5455327258529 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2007

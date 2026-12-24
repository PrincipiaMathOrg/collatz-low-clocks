set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2563.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2563, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2563 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2563.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2563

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










/-- Cell 0 at j = 2563: u = 0 + 2563*2 = 5126, B = 2952658, arrivals 82/96. -/
theorem cell0_arrivals :
    iter 82 2952658 = 1 ∧ iter 96 26573921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2952658 ↔ P 26573921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 95, value 2. -/
theorem cell0_meet : iter 95 2952658 = iter 95 26573921 := by
  decide +kernel
/-- Cell 1 at j = 2563: u = 1 + 2563*4 = 10253, B = 5905810, arrivals 121/121. -/
theorem cell1_arrivals :
    iter 121 5905810 = 1 ∧ iter 121 53152289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5905810 ↔ P 53152289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 39, value 1388. -/
theorem cell1_meet : iter 39 5905810 = iter 39 53152289 := by
  decide +kernel
/-- Cell 2 at j = 2563: u = 7 + 2563*8 = 20511, B = 11814418, arrivals 84/98. -/
theorem cell2_arrivals :
    iter 84 11814418 = 1 ∧ iter 98 106329761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11814418 ↔ P 106329761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 97, value 2. -/
theorem cell2_meet : iter 97 11814418 = iter 97 106329761 := by
  decide +kernel
/-- Cell 3 at j = 2563: u = 11 + 2563*16 = 41019, B = 23627026, arrivals 99/131. -/
theorem cell3_arrivals :
    iter 99 23627026 = 1 ∧ iter 131 212643233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23627026 ↔ P 212643233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 130, value 2. -/
theorem cell3_meet : iter 130 23627026 = iter 130 212643233 := by
  decide +kernel
/-- Cell 4 at j = 2563: u = 19 + 2563*32 = 82035, B = 47252242, arrivals 132/132. -/
theorem cell4_arrivals :
    iter 132 47252242 = 1 ∧ iter 132 425270177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47252242 ↔ P 425270177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 50, value 106679. -/
theorem cell4_meet : iter 50 47252242 = iter 50 425270177 := by
  decide +kernel
/-- Cell 5 at j = 2563: u = 3 + 2563*64 = 164035, B = 94484242, arrivals 87/101. -/
theorem cell5_arrivals :
    iter 87 94484242 = 1 ∧ iter 101 850358177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94484242 ↔ P 850358177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 100, value 2. -/
theorem cell5_meet : iter 100 94484242 = iter 100 850358177 := by
  decide +kernel
/-- Cell 6 at j = 2563: u = 99 + 2563*128 = 328163, B = 189021970, arrivals 210/145. -/
theorem cell6_arrivals :
    iter 210 189021970 = 1 ∧ iter 145 1701197729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189021970 ↔ P 1701197729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 189021970 ≠ iter k 1701197729 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2563: u = 35 + 2563*256 = 656163, B = 377949970, arrivals 184/119. -/
theorem cell7_arrivals :
    iter 184 377949970 = 1 ∧ iter 119 3401549729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377949970 ↔ P 3401549729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 377949970 ≠ iter k 3401549729 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2563: u = 419 + 2563*512 = 1312675, B = 756100882, arrivals 104/82. -/
theorem cell8_arrivals :
    iter 104 756100882 = 1 ∧ iter 82 6804907937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 756100882 ↔ P 6804907937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 103, value 2. -/
theorem cell8_meet : iter 103 756100882 = iter 103 6804907937 := by
  decide +kernel
/-- Cell 9 at j = 2563: u = 675 + 2563*1024 = 2625187, B = 1512107794, arrivals 105/105. -/
theorem cell9_arrivals :
    iter 105 1512107794 = 1 ∧ iter 105 13608970145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1512107794 ↔ P 13608970145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 52, value 31610. -/
theorem cell9_meet : iter 52 1512107794 = iter 52 13608970145 := by
  decide +kernel
/-- Cell 10 at j = 2563: u = 163 + 2563*2048 = 5249187, B = 3023531794, arrivals 187/84. -/
theorem cell10_arrivals :
    iter 187 3023531794 = 1 ∧ iter 84 27211786145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3023531794 ↔ P 27211786145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3023531794 ≠ iter k 27211786145 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2563: u = 1187 + 2563*4096 = 10499235, B = 6047559442, arrivals 139/139. -/
theorem cell11_arrivals :
    iter 139 6047559442 = 1 ∧ iter 139 54428034977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6047559442 ↔ P 54428034977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 74, value 3892340. -/
theorem cell11_meet : iter 74 6047559442 = iter 74 54428034977 := by
  decide +kernel
/-- Cell 12 at j = 2563: u = 7331 + 2563*8192 = 21003427, B = 12097974034, arrivals 192/216. -/
theorem cell12_arrivals :
    iter 192 12097974034 = 1 ∧ iter 216 108881766305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12097974034 ↔ P 108881766305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 215, value 2. -/
theorem cell12_meet : iter 215 12097974034 = iter 215 108881766305 := by
  decide +kernel
/-- Cell 13 at j = 2563: u = 3235 + 2563*16384 = 41995427, B = 24189366034, arrivals 125/236. -/
theorem cell13_arrivals :
    iter 125 24189366034 = 1 ∧ iter 236 217704294305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24189366034 ↔ P 217704294305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24189366034 ≠ iter k 217704294305 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2563: u = 11427 + 2563*32768 = 83995811, B = 48381587218, arrivals 172/110. -/
theorem cell14_arrivals :
    iter 172 48381587218 = 1 ∧ iter 110 435434284961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48381587218 ↔ P 435434284961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 171, value 2. -/
theorem cell14_meet : iter 171 48381587218 = iter 171 435434284961 := by
  decide +kernel
/-- Cell 16 at j = 2563: u = 27811 + 2563*131072 = 335965347, B = 193516039954, arrivals 285/128. -/
theorem cell16_arrivals :
    iter 285 193516039954 = 1 ∧ iter 128 1741644359585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193516039954 ↔ P 1741644359585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 193516039954 ≠ iter k 1741644359585 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2563: u = 224419 + 2563*262144 = 672099491, B = 387129306898, arrivals 99/221. -/
theorem cell17_arrivals :
    iter 99 387129306898 = 1 ∧ iter 221 3484163762081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387129306898 ↔ P 3484163762081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 220, value 2. -/
theorem cell17_meet : iter 220 387129306898 = iter 220 3484163762081 := by
  decide +kernel
/-- Cell 18 at j = 2563: u = 93347 + 2563*524288 = 1343843491, B = 774053850898, arrivals 114/114. -/
theorem cell18_arrivals :
    iter 114 774053850898 = 1 ∧ iter 114 6966484658081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 774053850898 ↔ P 6966484658081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 102, value 452. -/
theorem cell18_meet : iter 102 774053850898 = iter 102 6966484658081 := by
  decide +kernel
/-- Cell 28 at j = 2563: u = 409824419 + 2563*452984832 = 1161409948835, B = 668972130529042, arrivals 227/273. -/
theorem cell28_arrivals :
    iter 227 668972130529042 = 1 ∧ iter 273 6020749174761377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 668972130529042 ↔ P 6020749174761377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 272, value 2. -/
theorem cell28_meet : iter 272 668972130529042 = iter 272 6020749174761377 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2563: [6, 7, 10, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 189021970 ≠ iter k 1701197729 ∧
    iter k 377949970 ≠ iter k 3401549729 ∧
    iter k 3023531794 ≠ iter k 27211786145 ∧
    iter k 24189366034 ≠ iter k 217704294305 ∧
    iter k 193516039954 ≠ iter k 1741644359585 :=
  ⟨cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2563

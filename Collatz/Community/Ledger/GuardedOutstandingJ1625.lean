set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1625.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1625, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1625 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1625.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1625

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










/-- Cell 0 at j = 1625: u = 0 + 1625*2 = 3250, B = 1872082, arrivals 113/132. -/
theorem cell0_arrivals :
    iter 113 1872082 = 1 ∧ iter 132 16848737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1872082 ↔ P 16848737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1872082 ≠ iter k 16848737 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1625: u = 1 + 1625*4 = 6501, B = 3744658, arrivals 114/106. -/
theorem cell1_arrivals :
    iter 114 3744658 = 1 ∧ iter 106 33701921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3744658 ↔ P 33701921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 113, value 2. -/
theorem cell1_meet : iter 113 3744658 = iter 113 33701921 := by
  decide +kernel
/-- Cell 2 at j = 1625: u = 7 + 1625*8 = 13007, B = 7492114, arrivals 180/91. -/
theorem cell2_arrivals :
    iter 180 7492114 = 1 ∧ iter 91 67429025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7492114 ↔ P 67429025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7492114 ≠ iter k 67429025 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1625: u = 11 + 1625*16 = 26011, B = 14982418, arrivals 192/108. -/
theorem cell3_arrivals :
    iter 192 14982418 = 1 ∧ iter 108 134841761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14982418 ↔ P 134841761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 191, value 2. -/
theorem cell3_meet : iter 191 14982418 = iter 191 134841761 := by
  decide +kernel
/-- Cell 4 at j = 1625: u = 19 + 1625*32 = 52019, B = 29963026, arrivals 177/182. -/
theorem cell4_arrivals :
    iter 177 29963026 = 1 ∧ iter 182 269667233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29963026 ↔ P 269667233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 29963026 ≠ iter k 269667233 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1625: u = 3 + 1625*64 = 104003, B = 59905810, arrivals 110/110. -/
theorem cell5_arrivals :
    iter 110 59905810 = 1 ∧ iter 110 539152289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59905810 ↔ P 539152289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 65, value 335. -/
theorem cell5_meet : iter 65 59905810 = iter 65 539152289 := by
  decide +kernel
/-- Cell 6 at j = 1625: u = 99 + 1625*128 = 208099, B = 119865106, arrivals 95/184. -/
theorem cell6_arrivals :
    iter 95 119865106 = 1 ∧ iter 184 1078785953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119865106 ↔ P 1078785953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 119865106 ≠ iter k 1078785953 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1625: u = 35 + 1625*256 = 416035, B = 239636242, arrivals 112/112. -/
theorem cell7_arrivals :
    iter 112 239636242 = 1 ∧ iter 112 2156726177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239636242 ↔ P 2156726177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 35986025. -/
theorem cell7_meet : iter 17 239636242 = iter 17 2156726177 := by
  decide +kernel
/-- Cell 8 at j = 1625: u = 419 + 1625*512 = 832419, B = 479473426, arrivals 186/186. -/
theorem cell8_arrivals :
    iter 186 479473426 = 1 ∧ iter 186 4315260833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479473426 ↔ P 4315260833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 120, value 47. -/
theorem cell8_meet : iter 120 479473426 = iter 120 4315260833 := by
  decide +kernel
/-- Cell 9 at j = 1625: u = 675 + 1625*1024 = 1664675, B = 958852882, arrivals 98/187. -/
theorem cell9_arrivals :
    iter 98 958852882 = 1 ∧ iter 187 8629675937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 958852882 ↔ P 8629675937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 958852882 ≠ iter k 8629675937 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1625: u = 163 + 1625*2048 = 3328163, B = 1917021970, arrivals 169/115. -/
theorem cell10_arrivals :
    iter 169 1917021970 = 1 ∧ iter 115 17253197729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1917021970 ↔ P 17253197729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 168, value 2. -/
theorem cell10_meet : iter 168 1917021970 = iter 168 17253197729 := by
  decide +kernel
/-- Cell 11 at j = 1625: u = 1187 + 1625*4096 = 6657187, B = 3834539794, arrivals 100/100. -/
theorem cell11_arrivals :
    iter 100 3834539794 = 1 ∧ iter 100 34510858145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3834539794 ↔ P 34510858145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 136647263. -/
theorem cell11_meet : iter 27 3834539794 = iter 27 34510858145 := by
  decide +kernel
/-- Cell 12 at j = 1625: u = 7331 + 1625*8192 = 13319331, B = 7671934738, arrivals 101/190. -/
theorem cell12_arrivals :
    iter 101 7671934738 = 1 ∧ iter 190 69047412641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7671934738 ↔ P 69047412641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7671934738 ≠ iter k 69047412641 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1625: u = 3235 + 1625*16384 = 26627235, B = 15337287442, arrivals 102/191. -/
theorem cell13_arrivals :
    iter 102 15337287442 = 1 ∧ iter 191 138035586977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15337287442 ↔ P 138035586977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15337287442 ≠ iter k 138035586977 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1625: u = 11427 + 1625*32768 = 53259427, B = 30677430034, arrivals 192/276. -/
theorem cell14_arrivals :
    iter 192 30677430034 = 1 ∧ iter 276 276096870305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30677430034 ↔ P 276096870305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 275, value 2. -/
theorem cell14_meet : iter 275 30677430034 = iter 275 276096870305 := by
  decide +kernel
/-- Cell 16 at j = 1625: u = 27811 + 1625*131072 = 213019811, B = 122699411218, arrivals 175/156. -/
theorem cell16_arrivals :
    iter 175 122699411218 = 1 ∧ iter 156 1104294700961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122699411218 ↔ P 1104294700961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 122699411218 ≠ iter k 1104294700961 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1625: u = 224419 + 1625*262144 = 426208419, B = 245496049426, arrivals 195/190. -/
theorem cell17_arrivals :
    iter 195 245496049426 = 1 ∧ iter 190 2209464444833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245496049426 ↔ P 2209464444833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 245496049426 ≠ iter k 2209464444833 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1625: u = 93347 + 1625*524288 = 852061347, B = 490787335954, arrivals 123/223. -/
theorem cell18_arrivals :
    iter 123 490787335954 = 1 ∧ iter 223 4417086023585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490787335954 ↔ P 4417086023585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 222, value 2. -/
theorem cell18_meet : iter 222 490787335954 = iter 222 4417086023585 := by
  decide +kernel
/-- Cell 28 at j = 1625: u = 409824419 + 1625*452984832 = 736510176419, B = 424229861617426, arrivals 285/285. -/
theorem cell28_arrivals :
    iter 285 424229861617426 = 1 ∧ iter 285 3818068754556833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424229861617426 ↔ P 3818068754556833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 88580925236. -/
theorem cell28_meet : iter 36 424229861617426 = iter 36 3818068754556833 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1625: [0, 2, 4, 6, 9, 12, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1872082 ≠ iter k 16848737 ∧
    iter k 7492114 ≠ iter k 67429025 ∧
    iter k 29963026 ≠ iter k 269667233 ∧
    iter k 119865106 ≠ iter k 1078785953 ∧
    iter k 958852882 ≠ iter k 8629675937 ∧
    iter k 7671934738 ≠ iter k 69047412641 ∧
    iter k 15337287442 ≠ iter k 138035586977 ∧
    iter k 122699411218 ≠ iter k 1104294700961 ∧
    iter k 245496049426 ≠ iter k 2209464444833 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1625

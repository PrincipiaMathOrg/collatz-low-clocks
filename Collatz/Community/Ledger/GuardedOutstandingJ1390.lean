set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1390.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1390, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1390 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1390.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1390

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










/-- Cell 0 at j = 1390: u = 0 + 1390*2 = 2780, B = 1601362, arrivals 97/65. -/
theorem cell0_arrivals :
    iter 97 1601362 = 1 ∧ iter 65 14412257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1601362 ↔ P 14412257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 96, value 2. -/
theorem cell0_meet : iter 96 1601362 = iter 96 14412257 := by
  decide +kernel
/-- Cell 1 at j = 1390: u = 1 + 1390*4 = 5561, B = 3203218, arrivals 155/155. -/
theorem cell1_arrivals :
    iter 155 3203218 = 1 ∧ iter 155 28828961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3203218 ↔ P 28828961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 22, value 135290. -/
theorem cell1_meet : iter 22 3203218 = iter 22 28828961 := by
  decide +kernel
/-- Cell 2 at j = 1390: u = 7 + 1390*8 = 11127, B = 6409234, arrivals 129/137. -/
theorem cell2_arrivals :
    iter 129 6409234 = 1 ∧ iter 137 57683105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6409234 ↔ P 57683105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 136, value 2. -/
theorem cell2_meet : iter 136 6409234 = iter 136 57683105 := by
  decide +kernel
/-- Cell 3 at j = 1390: u = 11 + 1390*16 = 22251, B = 12816658, arrivals 73/73. -/
theorem cell3_arrivals :
    iter 73 12816658 = 1 ∧ iter 73 115349921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12816658 ↔ P 115349921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 25, value 608978. -/
theorem cell3_meet : iter 25 12816658 = iter 25 115349921 := by
  decide +kernel
/-- Cell 4 at j = 1390: u = 19 + 1390*32 = 44499, B = 25631506, arrivals 104/104. -/
theorem cell4_arrivals :
    iter 104 25631506 = 1 ∧ iter 104 230683553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25631506 ↔ P 230683553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 69, value 6518. -/
theorem cell4_meet : iter 69 25631506 = iter 69 230683553 := by
  decide +kernel
/-- Cell 5 at j = 1390: u = 3 + 1390*64 = 88963, B = 51242770, arrivals 102/102. -/
theorem cell5_arrivals :
    iter 102 51242770 = 1 ∧ iter 102 461184929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51242770 ↔ P 461184929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 6163028. -/
theorem cell5_meet : iter 30 51242770 = iter 30 461184929 := by
  decide +kernel
/-- Cell 6 at j = 1390: u = 99 + 1390*128 = 178019, B = 102539026, arrivals 160/76. -/
theorem cell6_arrivals :
    iter 160 102539026 = 1 ∧ iter 76 922851233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102539026 ↔ P 922851233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 159, value 2. -/
theorem cell6_meet : iter 159 102539026 = iter 159 922851233 := by
  decide +kernel
/-- Cell 7 at j = 1390: u = 35 + 1390*256 = 355875, B = 204984082, arrivals 123/180. -/
theorem cell7_arrivals :
    iter 123 204984082 = 1 ∧ iter 180 1844856737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204984082 ↔ P 1844856737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 204984082 ≠ iter k 1844856737 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1390: u = 419 + 1390*512 = 712099, B = 410169106, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 410169106 = 1 ∧ iter 108 3691521953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410169106 ↔ P 3691521953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 46196129. -/
theorem cell8_meet : iter 19 410169106 = iter 19 3691521953 := by
  decide +kernel
/-- Cell 9 at j = 1390: u = 675 + 1390*1024 = 1424035, B = 820244242, arrivals 74/144. -/
theorem cell9_arrivals :
    iter 74 820244242 = 1 ∧ iter 144 7382198177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 820244242 ↔ P 7382198177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 143, value 2. -/
theorem cell9_meet : iter 143 820244242 = iter 143 7382198177 := by
  decide +kernel
/-- Cell 10 at j = 1390: u = 163 + 1390*2048 = 2846883, B = 1639804690, arrivals 164/248. -/
theorem cell10_arrivals :
    iter 164 1639804690 = 1 ∧ iter 248 14758242209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1639804690 ↔ P 14758242209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 247, value 2. -/
theorem cell10_meet : iter 247 1639804690 = iter 247 14758242209 := by
  decide +kernel
/-- Cell 11 at j = 1390: u = 1187 + 1390*4096 = 5694627, B = 3280105234, arrivals 165/146. -/
theorem cell11_arrivals :
    iter 165 3280105234 = 1 ∧ iter 146 29520947105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3280105234 ↔ P 29520947105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3280105234 ≠ iter k 29520947105 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1390: u = 7331 + 1390*8192 = 11394211, B = 6563065618, arrivals 261/204. -/
theorem cell12_arrivals :
    iter 261 6563065618 = 1 ∧ iter 204 59067590561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6563065618 ↔ P 59067590561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6563065618 ≠ iter k 59067590561 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1390: u = 3235 + 1390*16384 = 22776995, B = 13119549202, arrivals 148/148. -/
theorem cell13_arrivals :
    iter 148 13119549202 = 1 ∧ iter 148 118075942817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13119549202 ↔ P 118075942817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 65, value 658946. -/
theorem cell13_meet : iter 65 13119549202 = iter 65 118075942817 := by
  decide +kernel
/-- Cell 14 at j = 1390: u = 11427 + 1390*32768 = 45558947, B = 26241953554, arrivals 168/114. -/
theorem cell14_arrivals :
    iter 168 26241953554 = 1 ∧ iter 114 236177581985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26241953554 ↔ P 236177581985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 167, value 2. -/
theorem cell14_meet : iter 167 26241953554 = iter 167 236177581985 := by
  decide +kernel
/-- Cell 16 at j = 1390: u = 27811 + 1390*131072 = 182217891, B = 104957505298, arrivals 273/254. -/
theorem cell16_arrivals :
    iter 273 104957505298 = 1 ∧ iter 254 944617547681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104957505298 ↔ P 944617547681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 104957505298 ≠ iter k 944617547681 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1390: u = 224419 + 1390*262144 = 364604579, B = 210012237586, arrivals 98/217. -/
theorem cell17_arrivals :
    iter 98 210012237586 = 1 ∧ iter 217 1890110138273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210012237586 ↔ P 1890110138273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 210012237586 ≠ iter k 1890110138273 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1390: u = 93347 + 1390*524288 = 728853667, B = 419819712274, arrivals 153/153. -/
theorem cell18_arrivals :
    iter 153 419819712274 = 1 ∧ iter 153 3778377410465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419819712274 ↔ P 3778377410465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 112, value 126947. -/
theorem cell18_meet : iter 112 419819712274 = iter 112 3778377410465 := by
  decide +kernel
/-- Cell 28 at j = 1390: u = 409824419 + 1390*452984832 = 630058740899, B = 362913834757906, arrivals 242/188. -/
theorem cell28_arrivals :
    iter 242 362913834757906 = 1 ∧ iter 188 3266224512821153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362913834757906 ↔ P 3266224512821153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 241, value 2. -/
theorem cell28_meet : iter 241 362913834757906 = iter 241 3266224512821153 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1390: [7, 11, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 204984082 ≠ iter k 1844856737 ∧
    iter k 3280105234 ≠ iter k 29520947105 ∧
    iter k 6563065618 ≠ iter k 59067590561 ∧
    iter k 104957505298 ≠ iter k 944617547681 ∧
    iter k 210012237586 ≠ iter k 1890110138273 :=
  ⟨cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1390

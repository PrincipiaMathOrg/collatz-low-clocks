set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2829.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2829, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2829 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2829.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2829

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










/-- Cell 0 at j = 2829: u = 0 + 2829*2 = 5658, B = 3259090, arrivals 136/109. -/
theorem cell0_arrivals :
    iter 136 3259090 = 1 ∧ iter 109 29331809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3259090 ↔ P 29331809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3259090 ≠ iter k 29331809 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2829: u = 1 + 2829*4 = 11317, B = 6518674, arrivals 80/118. -/
theorem cell1_arrivals :
    iter 80 6518674 = 1 ∧ iter 118 58668065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6518674 ↔ P 58668065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 117, value 2. -/
theorem cell1_meet : iter 117 6518674 = iter 117 58668065 := by
  decide +kernel
/-- Cell 2 at j = 2829: u = 7 + 2829*8 = 22639, B = 13040146, arrivals 73/157. -/
theorem cell2_arrivals :
    iter 73 13040146 = 1 ∧ iter 157 117361313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13040146 ↔ P 117361313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 156, value 2. -/
theorem cell2_meet : iter 156 13040146 = iter 156 117361313 := by
  decide +kernel
/-- Cell 3 at j = 2829: u = 11 + 2829*16 = 45275, B = 26078482, arrivals 147/120. -/
theorem cell3_arrivals :
    iter 147 26078482 = 1 ∧ iter 120 234706337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26078482 ↔ P 234706337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26078482 ≠ iter k 234706337 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2829: u = 19 + 2829*32 = 90547, B = 52155154, arrivals 148/159. -/
theorem cell4_arrivals :
    iter 148 52155154 = 1 ∧ iter 159 469396385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52155154 ↔ P 469396385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 52155154 ≠ iter k 469396385 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2829: u = 3 + 2829*64 = 181059, B = 104290066, arrivals 244/160. -/
theorem cell5_arrivals :
    iter 244 104290066 = 1 ∧ iter 160 938610593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104290066 ↔ P 938610593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 243, value 2. -/
theorem cell5_meet : iter 243 104290066 = iter 243 938610593 := by
  decide +kernel
/-- Cell 6 at j = 2829: u = 99 + 2829*128 = 362211, B = 208633618, arrivals 161/161. -/
theorem cell6_arrivals :
    iter 161 208633618 = 1 ∧ iter 161 1877702561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208633618 ↔ P 1877702561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 85, value 5312. -/
theorem cell6_meet : iter 85 208633618 = iter 85 1877702561 := by
  decide +kernel
/-- Cell 7 at j = 2829: u = 35 + 2829*256 = 724259, B = 417173266, arrivals 143/135. -/
theorem cell7_arrivals :
    iter 143 417173266 = 1 ∧ iter 135 3754559393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417173266 ↔ P 3754559393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 142, value 2. -/
theorem cell7_meet : iter 142 417173266 = iter 142 3754559393 := by
  decide +kernel
/-- Cell 8 at j = 2829: u = 419 + 2829*512 = 1448867, B = 834547474, arrivals 87/163. -/
theorem cell8_arrivals :
    iter 87 834547474 = 1 ∧ iter 163 7510927265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 834547474 ↔ P 7510927265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 162, value 2. -/
theorem cell8_meet : iter 162 834547474 = iter 162 7510927265 := by
  decide +kernel
/-- Cell 9 at j = 2829: u = 675 + 2829*1024 = 2897571, B = 1669000978, arrivals 88/153. -/
theorem cell9_arrivals :
    iter 88 1669000978 = 1 ∧ iter 153 15021008801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1669000978 ↔ P 15021008801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1669000978 ≠ iter k 15021008801 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2829: u = 163 + 2829*2048 = 5793955, B = 3337318162, arrivals 173/173. -/
theorem cell10_arrivals :
    iter 173 3337318162 = 1 ∧ iter 173 30035863457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3337318162 ↔ P 30035863457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 79, value 604118. -/
theorem cell10_meet : iter 79 3337318162 = iter 79 30035863457 := by
  decide +kernel
/-- Cell 11 at j = 2829: u = 1187 + 2829*4096 = 11588771, B = 6675132178, arrivals 155/139. -/
theorem cell11_arrivals :
    iter 155 6675132178 = 1 ∧ iter 139 60076189601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6675132178 ↔ P 60076189601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 154, value 2. -/
theorem cell11_meet : iter 154 6675132178 = iter 154 60076189601 := by
  decide +kernel
/-- Cell 12 at j = 2829: u = 7331 + 2829*8192 = 23182499, B = 13353119506, arrivals 159/129. -/
theorem cell12_arrivals :
    iter 159 13353119506 = 1 ∧ iter 129 120178075553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13353119506 ↔ P 120178075553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 158, value 2. -/
theorem cell12_meet : iter 158 13353119506 = iter 158 120178075553 := by
  decide +kernel
/-- Cell 13 at j = 2829: u = 3235 + 2829*16384 = 46353571, B = 26699656978, arrivals 168/214. -/
theorem cell13_arrivals :
    iter 168 26699656978 = 1 ∧ iter 214 240296912801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26699656978 ↔ P 240296912801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 213, value 2. -/
theorem cell13_meet : iter 213 26699656978 = iter 213 240296912801 := by
  decide +kernel
/-- Cell 14 at j = 2829: u = 11427 + 2829*32768 = 92712099, B = 53402169106, arrivals 161/158. -/
theorem cell14_arrivals :
    iter 161 53402169106 = 1 ∧ iter 158 480619521953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53402169106 ↔ P 480619521953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53402169106 ≠ iter k 480619521953 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2829: u = 27811 + 2829*131072 = 370830499, B = 213598367506, arrivals 217/217. -/
theorem cell16_arrivals :
    iter 217 213598367506 = 1 ∧ iter 217 1922385307553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213598367506 ↔ P 1922385307553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 202, value 38. -/
theorem cell16_meet : iter 202 213598367506 = iter 202 1922385307553 := by
  decide +kernel
/-- Cell 17 at j = 2829: u = 224419 + 2829*262144 = 741829795, B = 427293962002, arrivals 172/172. -/
theorem cell17_arrivals :
    iter 172 427293962002 = 1 ∧ iter 172 3845645658017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427293962002 ↔ P 3845645658017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 70, value 2012003. -/
theorem cell17_meet : iter 70 427293962002 = iter 70 3845645658017 := by
  decide +kernel
/-- Cell 18 at j = 2829: u = 93347 + 2829*524288 = 1483304099, B = 854383161106, arrivals 165/135. -/
theorem cell18_arrivals :
    iter 165 854383161106 = 1 ∧ iter 135 7689448449953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 854383161106 ↔ P 7689448449953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 164, value 2. -/
theorem cell18_meet : iter 164 854383161106 = iter 164 7689448449953 := by
  decide +kernel
/-- Cell 28 at j = 2829: u = 409824419 + 2829*452984832 = 1281903914147, B = 738376654548754, arrivals 281/140. -/
theorem cell28_arrivals :
    iter 281 738376654548754 = 1 ∧ iter 140 6645389890938785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 738376654548754 ↔ P 6645389890938785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 738376654548754 ≠ iter k 6645389890938785 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2829: [0, 3, 4, 9, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3259090 ≠ iter k 29331809 ∧
    iter k 26078482 ≠ iter k 234706337 ∧
    iter k 52155154 ≠ iter k 469396385 ∧
    iter k 1669000978 ≠ iter k 15021008801 ∧
    iter k 53402169106 ≠ iter k 480619521953 ∧
    iter k 738376654548754 ≠ iter k 6645389890938785 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2829

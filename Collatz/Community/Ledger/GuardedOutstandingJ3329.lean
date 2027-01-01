set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3329.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3329, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3329 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3329.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3329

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










/-- Cell 0 at j = 3329: u = 0 + 3329*2 = 6658, B = 3835090, arrivals 57/122. -/
theorem cell0_arrivals :
    iter 57 3835090 = 1 ∧ iter 122 34515809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3835090 ↔ P 34515809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3835090 ≠ iter k 34515809 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3329: u = 1 + 3329*4 = 13317, B = 7670674, arrivals 96/180. -/
theorem cell1_arrivals :
    iter 96 7670674 = 1 ∧ iter 180 69036065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7670674 ↔ P 69036065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 179, value 2. -/
theorem cell1_meet : iter 179 7670674 = iter 179 69036065 := by
  decide +kernel
/-- Cell 2 at j = 3329: u = 7 + 3329*8 = 26639, B = 15344146, arrivals 162/200. -/
theorem cell2_arrivals :
    iter 162 15344146 = 1 ∧ iter 200 138097313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15344146 ↔ P 138097313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 199, value 2. -/
theorem cell2_meet : iter 199 15344146 = iter 199 138097313 := by
  decide +kernel
/-- Cell 3 at j = 3329: u = 11 + 3329*16 = 53275, B = 30686482, arrivals 182/182. -/
theorem cell3_arrivals :
    iter 182 30686482 = 1 ∧ iter 182 276178337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30686482 ↔ P 276178337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 52, value 467633. -/
theorem cell3_meet : iter 52 30686482 = iter 52 276178337 := by
  decide +kernel
/-- Cell 4 at j = 3329: u = 19 + 3329*32 = 106547, B = 61371154, arrivals 172/91. -/
theorem cell4_arrivals :
    iter 172 61371154 = 1 ∧ iter 91 552340385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61371154 ↔ P 552340385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 61371154 ≠ iter k 552340385 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3329: u = 3 + 3329*64 = 213059, B = 122722066, arrivals 165/165. -/
theorem cell5_arrivals :
    iter 165 122722066 = 1 ∧ iter 165 1104498593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122722066 ↔ P 1104498593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 50, value 2493551. -/
theorem cell5_meet : iter 50 122722066 = iter 50 1104498593 := by
  decide +kernel
/-- Cell 6 at j = 3329: u = 99 + 3329*128 = 426211, B = 245497618, arrivals 185/185. -/
theorem cell6_arrivals :
    iter 185 245497618 = 1 ∧ iter 185 2209478561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245497618 ↔ P 2209478561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 93, value 5933. -/
theorem cell6_meet : iter 93 245497618 = iter 93 2209478561 := by
  decide +kernel
/-- Cell 7 at j = 3329: u = 35 + 3329*256 = 852259, B = 490901266, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 490901266 = 1 ∧ iter 94 4418111393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490901266 ↔ P 4418111393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 73718336. -/
theorem cell7_meet : iter 17 490901266 = iter 17 4418111393 := by
  decide +kernel
/-- Cell 8 at j = 3329: u = 419 + 3329*512 = 1704867, B = 982003474, arrivals 168/168. -/
theorem cell8_arrivals :
    iter 168 982003474 = 1 ∧ iter 168 8838031265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 982003474 ↔ P 8838031265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 279956594. -/
theorem cell8_meet : iter 24 982003474 = iter 24 8838031265 := by
  decide +kernel
/-- Cell 9 at j = 3329: u = 675 + 3329*1024 = 3409571, B = 1963912978, arrivals 188/188. -/
theorem cell9_arrivals :
    iter 188 1963912978 = 1 ∧ iter 188 17675216801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1963912978 ↔ P 17675216801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 186628799. -/
theorem cell9_meet : iter 24 1963912978 = iter 24 17675216801 := by
  decide +kernel
/-- Cell 10 at j = 3329: u = 163 + 3329*2048 = 6817955, B = 3927142162, arrivals 132/216. -/
theorem cell10_arrivals :
    iter 132 3927142162 = 1 ∧ iter 216 35344279457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3927142162 ↔ P 35344279457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 215, value 2. -/
theorem cell10_meet : iter 215 3927142162 = iter 215 35344279457 := by
  decide +kernel
/-- Cell 11 at j = 3329: u = 1187 + 3329*4096 = 13636771, B = 7854780178, arrivals 209/209. -/
theorem cell11_arrivals :
    iter 209 7854780178 = 1 ∧ iter 209 70693021601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7854780178 ↔ P 70693021601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 80, value 2132792. -/
theorem cell11_meet : iter 80 7854780178 = iter 80 70693021601 := by
  decide +kernel
/-- Cell 12 at j = 3329: u = 7331 + 3329*8192 = 27278499, B = 15712415506, arrivals 172/180. -/
theorem cell12_arrivals :
    iter 172 15712415506 = 1 ∧ iter 180 141411739553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15712415506 ↔ P 141411739553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 179, value 2. -/
theorem cell12_meet : iter 179 15712415506 = iter 179 141411739553 := by
  decide +kernel
/-- Cell 13 at j = 3329: u = 3235 + 3329*16384 = 54545571, B = 31418248978, arrivals 149/230. -/
theorem cell13_arrivals :
    iter 149 31418248978 = 1 ∧ iter 230 282764240801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31418248978 ↔ P 282764240801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31418248978 ≠ iter k 282764240801 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3329: u = 11427 + 3329*32768 = 109096099, B = 62839353106, arrivals 193/193. -/
theorem cell14_arrivals :
    iter 193 62839353106 = 1 ∧ iter 193 565554177953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62839353106 ↔ P 565554177953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 95, value 14060. -/
theorem cell14_meet : iter 95 62839353106 = iter 95 565554177953 := by
  decide +kernel
/-- Cell 16 at j = 3329: u = 27811 + 3329*131072 = 436366499, B = 251347103506, arrivals 203/176. -/
theorem cell16_arrivals :
    iter 203 251347103506 = 1 ∧ iter 176 2262123931553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251347103506 ↔ P 2262123931553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 251347103506 ≠ iter k 2262123931553 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3329: u = 224419 + 3329*262144 = 872901795, B = 502791434002, arrivals 185/223. -/
theorem cell17_arrivals :
    iter 185 502791434002 = 1 ∧ iter 223 4525122906017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502791434002 ↔ P 4525122906017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 222, value 2. -/
theorem cell17_meet : iter 222 502791434002 = iter 222 4525122906017 := by
  decide +kernel
/-- Cell 18 at j = 3329: u = 93347 + 3329*524288 = 1745448099, B = 1005378105106, arrivals 262/189. -/
theorem cell18_arrivals :
    iter 262 1005378105106 = 1 ∧ iter 189 9048402945953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1005378105106 ↔ P 9048402945953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1005378105106 ≠ iter k 9048402945953 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3329: u = 409824419 + 3329*452984832 = 1508396330147, B = 868836286164754, arrivals 191/229. -/
theorem cell28_arrivals :
    iter 191 868836286164754 = 1 ∧ iter 229 7819526575482785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 868836286164754 ↔ P 7819526575482785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 228, value 2. -/
theorem cell28_meet : iter 228 868836286164754 = iter 228 7819526575482785 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3329: [0, 4, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3835090 ≠ iter k 34515809 ∧
    iter k 61371154 ≠ iter k 552340385 ∧
    iter k 31418248978 ≠ iter k 282764240801 ∧
    iter k 251347103506 ≠ iter k 2262123931553 ∧
    iter k 1005378105106 ≠ iter k 9048402945953 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3329

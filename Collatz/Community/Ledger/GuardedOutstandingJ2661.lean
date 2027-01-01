set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2661.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2661, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2661 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2661.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2661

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










/-- Cell 0 at j = 2661: u = 0 + 2661*2 = 5322, B = 3065554, arrivals 147/147. -/
theorem cell0_arrivals :
    iter 147 3065554 = 1 ∧ iter 147 27589985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3065554 ↔ P 27589985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 35, value 103700. -/
theorem cell0_meet : iter 35 3065554 = iter 35 27589985 := by
  decide +kernel
/-- Cell 1 at j = 2661: u = 1 + 2661*4 = 10645, B = 6131602, arrivals 64/186. -/
theorem cell1_arrivals :
    iter 64 6131602 = 1 ∧ iter 186 55184417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6131602 ↔ P 55184417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 185, value 2. -/
theorem cell1_meet : iter 185 6131602 = iter 185 55184417 := by
  decide +kernel
/-- Cell 2 at j = 2661: u = 7 + 2661*8 = 21295, B = 12266002, arrivals 111/92. -/
theorem cell2_arrivals :
    iter 111 12266002 = 1 ∧ iter 92 110394017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12266002 ↔ P 110394017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12266002 ≠ iter k 110394017 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2661: u = 11 + 2661*16 = 42587, B = 24530194, arrivals 150/150. -/
theorem cell3_arrivals :
    iter 150 24530194 = 1 ∧ iter 150 220771745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24530194 ↔ P 220771745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 59, value 974. -/
theorem cell3_meet : iter 59 24530194 = iter 59 220771745 := by
  decide +kernel
/-- Cell 4 at j = 2661: u = 19 + 2661*32 = 85171, B = 49058578, arrivals 197/159. -/
theorem cell4_arrivals :
    iter 197 49058578 = 1 ∧ iter 159 441527201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49058578 ↔ P 441527201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 196, value 2. -/
theorem cell4_meet : iter 196 49058578 = iter 196 441527201 := by
  decide +kernel
/-- Cell 5 at j = 2661: u = 3 + 2661*64 = 170307, B = 98096914, arrivals 79/79. -/
theorem cell5_arrivals :
    iter 79 98096914 = 1 ∧ iter 79 882872225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98096914 ↔ P 882872225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 5899115. -/
theorem cell5_meet : iter 31 98096914 = iter 31 882872225 := by
  decide +kernel
/-- Cell 6 at j = 2661: u = 99 + 2661*128 = 340707, B = 196247314, arrivals 164/199. -/
theorem cell6_arrivals :
    iter 164 196247314 = 1 ∧ iter 199 1766225825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196247314 ↔ P 1766225825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 196247314 ≠ iter k 1766225825 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2661: u = 35 + 2661*256 = 681251, B = 392400658, arrivals 154/78. -/
theorem cell7_arrivals :
    iter 154 392400658 = 1 ∧ iter 78 3531605921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392400658 ↔ P 3531605921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 153, value 2. -/
theorem cell7_meet : iter 153 392400658 = iter 153 3531605921 := by
  decide +kernel
/-- Cell 8 at j = 2661: u = 419 + 2661*512 = 1362851, B = 785002258, arrivals 109/201. -/
theorem cell8_arrivals :
    iter 109 785002258 = 1 ∧ iter 201 7065020321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 785002258 ↔ P 7065020321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 200, value 2. -/
theorem cell8_meet : iter 200 785002258 = iter 200 7065020321 := by
  decide +kernel
/-- Cell 9 at j = 2661: u = 675 + 2661*1024 = 2725539, B = 1569910546, arrivals 202/202. -/
theorem cell9_arrivals :
    iter 202 1569910546 = 1 ∧ iter 202 14129194913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1569910546 ↔ P 14129194913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 62, value 210269. -/
theorem cell9_meet : iter 62 1569910546 = iter 62 14129194913 := by
  decide +kernel
/-- Cell 10 at j = 2661: u = 163 + 2661*2048 = 5449891, B = 3139137298, arrivals 203/260. -/
theorem cell10_arrivals :
    iter 203 3139137298 = 1 ∧ iter 260 28252235681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3139137298 ↔ P 28252235681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3139137298 ≠ iter k 28252235681 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2661: u = 1187 + 2661*4096 = 10900643, B = 6278770450, arrivals 196/223. -/
theorem cell11_arrivals :
    iter 196 6278770450 = 1 ∧ iter 223 56508934049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6278770450 ↔ P 56508934049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6278770450 ≠ iter k 56508934049 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2661: u = 7331 + 2661*8192 = 21806243, B = 12560396050, arrivals 102/219. -/
theorem cell12_arrivals :
    iter 102 12560396050 = 1 ∧ iter 219 113043564449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12560396050 ↔ P 113043564449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12560396050 ≠ iter k 113043564449 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2661: u = 3235 + 2661*16384 = 43601059, B = 25114210066, arrivals 160/244. -/
theorem cell13_arrivals :
    iter 160 25114210066 = 1 ∧ iter 244 226027890593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25114210066 ↔ P 226027890593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 243, value 2. -/
theorem cell13_meet : iter 243 25114210066 = iter 243 226027890593 := by
  decide +kernel
/-- Cell 14 at j = 2661: u = 11427 + 2661*32768 = 87207075, B = 50231275282, arrivals 199/199. -/
theorem cell14_arrivals :
    iter 199 50231275282 = 1 ∧ iter 199 452081477537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50231275282 ↔ P 452081477537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 31, value 335631845. -/
theorem cell14_meet : iter 31 50231275282 = iter 31 452081477537 := by
  decide +kernel
/-- Cell 16 at j = 2661: u = 27811 + 2661*131072 = 348810403, B = 200914792210, arrivals 247/201. -/
theorem cell16_arrivals :
    iter 247 200914792210 = 1 ∧ iter 201 1808233129889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200914792210 ↔ P 1808233129889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 246, value 2. -/
theorem cell16_meet : iter 246 200914792210 = iter 246 1808233129889 := by
  decide +kernel
/-- Cell 17 at j = 2661: u = 224419 + 2661*262144 = 697789603, B = 401926811410, arrivals 118/202. -/
theorem cell17_arrivals :
    iter 118 401926811410 = 1 ∧ iter 202 3617341302689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401926811410 ↔ P 3617341302689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 201, value 2. -/
theorem cell17_meet : iter 201 401926811410 = iter 201 3617341302689 := by
  decide +kernel
/-- Cell 18 at j = 2661: u = 93347 + 2661*524288 = 1395223715, B = 803648859922, arrivals 249/176. -/
theorem cell18_arrivals :
    iter 249 803648859922 = 1 ∧ iter 176 7232839739297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 803648859922 ↔ P 7232839739297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 803648859922 ≠ iter k 7232839739297 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2661: u = 409824419 + 2661*452984832 = 1205802462371, B = 694542218325778, arrivals 246/170. -/
theorem cell28_arrivals :
    iter 246 694542218325778 = 1 ∧ iter 170 6250879964932001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 694542218325778 ↔ P 6250879964932001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 245, value 2. -/
theorem cell28_meet : iter 245 694542218325778 = iter 245 6250879964932001 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2661: [2, 6, 10, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12266002 ≠ iter k 110394017 ∧
    iter k 196247314 ≠ iter k 1766225825 ∧
    iter k 3139137298 ≠ iter k 28252235681 ∧
    iter k 6278770450 ≠ iter k 56508934049 ∧
    iter k 12560396050 ≠ iter k 113043564449 ∧
    iter k 803648859922 ≠ iter k 7232839739297 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2661

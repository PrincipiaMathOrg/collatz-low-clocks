set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2503.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2503, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2503 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2503.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2503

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










/-- Cell 0 at j = 2503: u = 0 + 2503*2 = 5006, B = 2883538, arrivals 139/112. -/
theorem cell0_arrivals :
    iter 139 2883538 = 1 ∧ iter 112 25951841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2883538 ↔ P 25951841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2883538 ≠ iter k 25951841 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2503: u = 1 + 2503*4 = 10013, B = 5767570, arrivals 94/140. -/
theorem cell1_arrivals :
    iter 94 5767570 = 1 ∧ iter 140 51908129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5767570 ↔ P 51908129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 139, value 2. -/
theorem cell1_meet : iter 139 5767570 = iter 139 51908129 := by
  decide +kernel
/-- Cell 2 at j = 2503: u = 7 + 2503*8 = 20031, B = 11537938, arrivals 114/122. -/
theorem cell2_arrivals :
    iter 114 11537938 = 1 ∧ iter 122 103841441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11537938 ↔ P 103841441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 11537938 = iter 121 103841441 := by
  decide +kernel
/-- Cell 3 at j = 2503: u = 11 + 2503*16 = 40059, B = 23074066, arrivals 69/104. -/
theorem cell3_arrivals :
    iter 69 23074066 = 1 ∧ iter 104 207666593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23074066 ↔ P 207666593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23074066 ≠ iter k 207666593 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2503: u = 19 + 2503*32 = 80115, B = 46146322, arrivals 162/162. -/
theorem cell4_arrivals :
    iter 162 46146322 = 1 ∧ iter 162 415316897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46146322 ↔ P 415316897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 50, value 312545. -/
theorem cell4_meet : iter 50 46146322 = iter 50 415316897 := by
  decide +kernel
/-- Cell 5 at j = 2503: u = 3 + 2503*64 = 160195, B = 92272402, arrivals 71/71. -/
theorem cell5_arrivals :
    iter 71 92272402 = 1 ∧ iter 71 830451617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92272402 ↔ P 830451617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 11691413. -/
theorem cell5_meet : iter 22 92272402 = iter 22 830451617 := by
  decide +kernel
/-- Cell 6 at j = 2503: u = 99 + 2503*128 = 320483, B = 184598290, arrivals 126/126. -/
theorem cell6_arrivals :
    iter 126 184598290 = 1 ∧ iter 126 1661384609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184598290 ↔ P 1661384609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 5550464. -/
theorem cell6_meet : iter 32 184598290 = iter 32 1661384609 := by
  decide +kernel
/-- Cell 7 at j = 2503: u = 35 + 2503*256 = 640803, B = 369102610, arrivals 192/73. -/
theorem cell7_arrivals :
    iter 192 369102610 = 1 ∧ iter 73 3321923489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369102610 ↔ P 3321923489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 369102610 ≠ iter k 3321923489 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2503: u = 419 + 2503*512 = 1281955, B = 738406162, arrivals 93/166. -/
theorem cell8_arrivals :
    iter 93 738406162 = 1 ∧ iter 166 6645655457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 738406162 ↔ P 6645655457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 738406162 ≠ iter k 6645655457 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2503: u = 675 + 2503*1024 = 2563747, B = 1476718354, arrivals 129/129. -/
theorem cell9_arrivals :
    iter 129 1476718354 = 1 ∧ iter 129 13290465185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1476718354 ↔ P 13290465185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 48, value 4445180. -/
theorem cell9_meet : iter 48 1476718354 = iter 48 13290465185 := by
  decide +kernel
/-- Cell 10 at j = 2503: u = 163 + 2503*2048 = 5126307, B = 2952752914, arrivals 76/160. -/
theorem cell10_arrivals :
    iter 76 2952752914 = 1 ∧ iter 160 26574776225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2952752914 ↔ P 26574776225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 159, value 2. -/
theorem cell10_meet : iter 159 2952752914 = iter 159 26574776225 := by
  decide +kernel
/-- Cell 11 at j = 2503: u = 1187 + 2503*4096 = 10253475, B = 5906001682, arrivals 161/177. -/
theorem cell11_arrivals :
    iter 161 5906001682 = 1 ∧ iter 177 53154015137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5906001682 ↔ P 53154015137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 176, value 2. -/
theorem cell11_meet : iter 176 5906001682 = iter 176 53154015137 := by
  decide +kernel
/-- Cell 12 at j = 2503: u = 7331 + 2503*8192 = 20511907, B = 11814858514, arrivals 132/200. -/
theorem cell12_arrivals :
    iter 132 11814858514 = 1 ∧ iter 200 106333726625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11814858514 ↔ P 106333726625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 199, value 2. -/
theorem cell12_meet : iter 199 11814858514 = iter 199 106333726625 := by
  decide +kernel
/-- Cell 13 at j = 2503: u = 3235 + 2503*16384 = 41012387, B = 23623134994, arrivals 247/236. -/
theorem cell13_arrivals :
    iter 247 23623134994 = 1 ∧ iter 236 212608214945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23623134994 ↔ P 212608214945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23623134994 ≠ iter k 212608214945 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2503: u = 11427 + 2503*32768 = 82029731, B = 47249125138, arrivals 99/164. -/
theorem cell14_arrivals :
    iter 99 47249125138 = 1 ∧ iter 164 425242126241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47249125138 ↔ P 425242126241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 47249125138 ≠ iter k 425242126241 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2503: u = 27811 + 2503*131072 = 328101027, B = 188986191634, arrivals 239/239. -/
theorem cell16_arrivals :
    iter 239 188986191634 = 1 ∧ iter 239 1700875724705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188986191634 ↔ P 1700875724705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 674229683. -/
theorem cell16_meet : iter 43 188986191634 = iter 43 1700875724705 := by
  decide +kernel
/-- Cell 17 at j = 2503: u = 224419 + 2503*262144 = 656370851, B = 378069610258, arrivals 118/202. -/
theorem cell17_arrivals :
    iter 118 378069610258 = 1 ∧ iter 202 3402626492321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378069610258 ↔ P 3402626492321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 201, value 2. -/
theorem cell17_meet : iter 201 378069610258 = iter 201 3402626492321 := by
  decide +kernel
/-- Cell 18 at j = 2503: u = 93347 + 2503*524288 = 1312386211, B = 755934457618, arrivals 111/233. -/
theorem cell18_arrivals :
    iter 111 755934457618 = 1 ∧ iter 233 6803410118561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 755934457618 ↔ P 6803410118561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 232, value 2. -/
theorem cell18_meet : iter 232 755934457618 = iter 232 6803410118561 := by
  decide +kernel
/-- Cell 28 at j = 2503: u = 409824419 + 2503*452984832 = 1134230858915, B = 653316974735122, arrivals 211/211. -/
theorem cell28_arrivals :
    iter 211 653316974735122 = 1 ∧ iter 211 5879852772616097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 653316974735122 ↔ P 5879852772616097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 49, value 4046497247. -/
theorem cell28_meet : iter 49 653316974735122 = iter 49 5879852772616097 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2503: [0, 3, 7, 8, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2883538 ≠ iter k 25951841 ∧
    iter k 23074066 ≠ iter k 207666593 ∧
    iter k 369102610 ≠ iter k 3321923489 ∧
    iter k 738406162 ≠ iter k 6645655457 ∧
    iter k 23623134994 ≠ iter k 212608214945 ∧
    iter k 47249125138 ≠ iter k 425242126241 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell7_never_meet k, cell8_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2503

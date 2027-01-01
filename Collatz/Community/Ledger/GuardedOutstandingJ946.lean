set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 946.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 946, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 946 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 946.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ946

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










/-- Cell 0 at j = 946: u = 0 + 946*2 = 1892, B = 1089874, arrivals 98/174. -/
theorem cell0_arrivals :
    iter 98 1089874 = 1 ∧ iter 174 9808865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1089874 ↔ P 9808865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 173, value 2. -/
theorem cell0_meet : iter 173 1089874 = iter 173 9808865 := by
  decide +kernel
/-- Cell 1 at j = 946: u = 1 + 946*4 = 3785, B = 2180242, arrivals 110/64. -/
theorem cell1_arrivals :
    iter 110 2180242 = 1 ∧ iter 64 19622177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2180242 ↔ P 19622177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 109, value 2. -/
theorem cell1_meet : iter 109 2180242 = iter 109 19622177 := by
  decide +kernel
/-- Cell 2 at j = 946: u = 7 + 946*8 = 7575, B = 4363282, arrivals 65/203. -/
theorem cell2_arrivals :
    iter 65 4363282 = 1 ∧ iter 203 39269537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4363282 ↔ P 39269537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 202, value 2. -/
theorem cell2_meet : iter 202 4363282 = iter 202 39269537 := by
  decide +kernel
/-- Cell 3 at j = 946: u = 11 + 946*16 = 15147, B = 8724754, arrivals 139/139. -/
theorem cell3_arrivals :
    iter 139 8724754 = 1 ∧ iter 139 78522785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8724754 ↔ P 78522785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 133, value 20. -/
theorem cell3_meet : iter 133 8724754 = iter 133 78522785 := by
  decide +kernel
/-- Cell 4 at j = 946: u = 19 + 946*32 = 30291, B = 17447698, arrivals 140/102. -/
theorem cell4_arrivals :
    iter 140 17447698 = 1 ∧ iter 102 157029281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17447698 ↔ P 157029281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 139, value 2. -/
theorem cell4_meet : iter 139 17447698 = iter 139 157029281 := by
  decide +kernel
/-- Cell 5 at j = 946: u = 3 + 946*64 = 60547, B = 34875154, arrivals 206/179. -/
theorem cell5_arrivals :
    iter 206 34875154 = 1 ∧ iter 179 313876385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34875154 ↔ P 313876385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 34875154 ≠ iter k 313876385 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 946: u = 99 + 946*128 = 121187, B = 69803794, arrivals 134/264. -/
theorem cell6_arrivals :
    iter 134 69803794 = 1 ∧ iter 264 628234145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69803794 ↔ P 628234145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 263, value 2. -/
theorem cell6_meet : iter 263 69803794 = iter 263 628234145 := by
  decide +kernel
/-- Cell 7 at j = 946: u = 35 + 946*256 = 242211, B = 139513618, arrivals 78/124. -/
theorem cell7_arrivals :
    iter 78 139513618 = 1 ∧ iter 124 1255622561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139513618 ↔ P 1255622561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 123, value 2. -/
theorem cell7_meet : iter 123 139513618 = iter 123 1255622561 := by
  decide +kernel
/-- Cell 8 at j = 946: u = 419 + 946*512 = 484771, B = 279228178, arrivals 71/71. -/
theorem cell8_arrivals :
    iter 71 279228178 = 1 ∧ iter 71 2513053601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279228178 ↔ P 2513053601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 47172962. -/
theorem cell8_meet : iter 20 279228178 = iter 20 2513053601 := by
  decide +kernel
/-- Cell 9 at j = 946: u = 675 + 946*1024 = 969379, B = 558362386, arrivals 118/183. -/
theorem cell9_arrivals :
    iter 118 558362386 = 1 ∧ iter 183 5025261473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558362386 ↔ P 5025261473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 558362386 ≠ iter k 5025261473 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 946: u = 163 + 946*2048 = 1937571, B = 1116040978, arrivals 81/108. -/
theorem cell10_arrivals :
    iter 81 1116040978 = 1 ∧ iter 108 10044368801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1116040978 ↔ P 10044368801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1116040978 ≠ iter k 10044368801 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 946: u = 1187 + 946*4096 = 3876003, B = 2232577810, arrivals 128/185. -/
theorem cell11_arrivals :
    iter 128 2232577810 = 1 ∧ iter 185 20093200289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2232577810 ↔ P 20093200289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2232577810 ≠ iter k 20093200289 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 946: u = 7331 + 946*8192 = 7756963, B = 4468010770, arrivals 121/270. -/
theorem cell12_arrivals :
    iter 121 4468010770 = 1 ∧ iter 270 40212096929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4468010770 ↔ P 40212096929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4468010770 ≠ iter k 40212096929 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 946: u = 3235 + 946*16384 = 15502499, B = 8929439506, arrivals 209/111. -/
theorem cell13_arrivals :
    iter 209 8929439506 = 1 ∧ iter 111 80364955553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8929439506 ↔ P 80364955553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 208, value 2. -/
theorem cell13_meet : iter 208 8929439506 = iter 208 80364955553 := by
  decide +kernel
/-- Cell 14 at j = 946: u = 11427 + 946*32768 = 31009955, B = 17861734162, arrivals 131/96. -/
theorem cell14_arrivals :
    iter 131 17861734162 = 1 ∧ iter 96 160755607457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17861734162 ↔ P 160755607457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 17861734162 ≠ iter k 160755607457 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 946: u = 27811 + 946*131072 = 124021923, B = 71436627730, arrivals 217/217. -/
theorem cell16_arrivals :
    iter 217 71436627730 = 1 ∧ iter 217 642929649569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71436627730 ↔ P 642929649569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 50, value 17919731. -/
theorem cell16_meet : iter 50 71436627730 = iter 50 642929649569 := by
  decide +kernel
/-- Cell 17 at j = 946: u = 224419 + 946*262144 = 248212643, B = 142970482450, arrivals 191/172. -/
theorem cell17_arrivals :
    iter 191 142970482450 = 1 ∧ iter 172 1286734342049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142970482450 ↔ P 1286734342049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 142970482450 ≠ iter k 1286734342049 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 946: u = 93347 + 946*524288 = 496069795, B = 285736202002, arrivals 135/192. -/
theorem cell18_arrivals :
    iter 135 285736202002 = 1 ∧ iter 192 2571625818017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285736202002 ↔ P 2571625818017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 285736202002 ≠ iter k 2571625818017 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 946: u = 409824419 + 946*452984832 = 428933475491, B = 247065681882898, arrivals 224/251. -/
theorem cell28_arrivals :
    iter 224 247065681882898 = 1 ∧ iter 251 2223591136946081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247065681882898 ↔ P 2223591136946081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 247065681882898 ≠ iter k 2223591136946081 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 946: [5, 9, 10, 11, 12, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 34875154 ≠ iter k 313876385 ∧
    iter k 558362386 ≠ iter k 5025261473 ∧
    iter k 1116040978 ≠ iter k 10044368801 ∧
    iter k 2232577810 ≠ iter k 20093200289 ∧
    iter k 4468010770 ≠ iter k 40212096929 ∧
    iter k 17861734162 ≠ iter k 160755607457 ∧
    iter k 142970482450 ≠ iter k 1286734342049 ∧
    iter k 285736202002 ≠ iter k 2571625818017 ∧
    iter k 247065681882898 ≠ iter k 2223591136946081 :=
  ⟨cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ946

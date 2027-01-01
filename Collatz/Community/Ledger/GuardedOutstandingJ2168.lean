set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2168.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2168, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2168 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2168.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2168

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










/-- Cell 0 at j = 2168: u = 0 + 2168*2 = 4336, B = 2497618, arrivals 107/180. -/
theorem cell0_arrivals :
    iter 107 2497618 = 1 ∧ iter 180 22478561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2497618 ↔ P 22478561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2497618 ≠ iter k 22478561 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2168: u = 1 + 2168*4 = 8673, B = 4995730, arrivals 154/154. -/
theorem cell1_arrivals :
    iter 154 4995730 = 1 ∧ iter 154 44961569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4995730 ↔ P 44961569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 87, value 2576. -/
theorem cell1_meet : iter 87 4995730 = iter 87 44961569 := by
  decide +kernel
/-- Cell 2 at j = 2168: u = 7 + 2168*8 = 17351, B = 9994258, arrivals 79/209. -/
theorem cell2_arrivals :
    iter 79 9994258 = 1 ∧ iter 209 89948321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9994258 ↔ P 89948321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 208, value 2. -/
theorem cell2_meet : iter 208 9994258 = iter 208 89948321 := by
  decide +kernel
/-- Cell 3 at j = 2168: u = 11 + 2168*16 = 34699, B = 19986706, arrivals 110/221. -/
theorem cell3_arrivals :
    iter 110 19986706 = 1 ∧ iter 221 179880353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19986706 ↔ P 179880353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19986706 ≠ iter k 179880353 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2168: u = 19 + 2168*32 = 69395, B = 39971602, arrivals 157/222. -/
theorem cell4_arrivals :
    iter 157 39971602 = 1 ∧ iter 222 359744417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39971602 ↔ P 359744417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39971602 ≠ iter k 359744417 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2168: u = 3 + 2168*64 = 138755, B = 79922962, arrivals 185/185. -/
theorem cell5_arrivals :
    iter 185 79922962 = 1 ∧ iter 185 719306657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79922962 ↔ P 719306657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 12165734. -/
theorem cell5_meet : iter 36 79922962 = iter 36 719306657 := by
  decide +kernel
/-- Cell 6 at j = 2168: u = 99 + 2168*128 = 277603, B = 159899410, arrivals 121/121. -/
theorem cell6_arrivals :
    iter 121 159899410 = 1 ∧ iter 121 1439094689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159899410 ↔ P 1439094689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 53, value 3655064. -/
theorem cell6_meet : iter 53 159899410 = iter 53 1439094689 := by
  decide +kernel
/-- Cell 7 at j = 2168: u = 35 + 2168*256 = 555043, B = 319704850, arrivals 98/98. -/
theorem cell7_arrivals :
    iter 98 319704850 = 1 ∧ iter 98 2877343649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319704850 ↔ P 2877343649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 32006585. -/
theorem cell7_meet : iter 16 319704850 = iter 16 2877343649 := by
  decide +kernel
/-- Cell 8 at j = 2168: u = 419 + 2168*512 = 1110435, B = 639610642, arrivals 123/123. -/
theorem cell8_arrivals :
    iter 123 639610642 = 1 ∧ iter 123 5756495777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 639610642 ↔ P 5756495777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 48024965. -/
theorem cell8_meet : iter 18 639610642 = iter 18 5756495777 := by
  decide +kernel
/-- Cell 9 at j = 2168: u = 675 + 2168*1024 = 2220707, B = 1279127314, arrivals 116/86. -/
theorem cell9_arrivals :
    iter 116 1279127314 = 1 ∧ iter 86 11512145825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1279127314 ↔ P 11512145825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 115, value 2. -/
theorem cell9_meet : iter 115 1279127314 = iter 115 11512145825 := by
  decide +kernel
/-- Cell 10 at j = 2168: u = 163 + 2168*2048 = 4440227, B = 2557570834, arrivals 117/182. -/
theorem cell10_arrivals :
    iter 117 2557570834 = 1 ∧ iter 182 23018137505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2557570834 ↔ P 23018137505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2557570834 ≠ iter k 23018137505 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2168: u = 1187 + 2168*4096 = 8881315, B = 5115637522, arrivals 118/191. -/
theorem cell11_arrivals :
    iter 118 5115637522 = 1 ∧ iter 191 46040737697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5115637522 ↔ P 46040737697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5115637522 ≠ iter k 46040737697 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2168: u = 7331 + 2168*8192 = 17767587, B = 10234130194, arrivals 219/257. -/
theorem cell12_arrivals :
    iter 219 10234130194 = 1 ∧ iter 257 92107171745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10234130194 ↔ P 92107171745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 256, value 2. -/
theorem cell12_meet : iter 256 10234130194 = iter 256 92107171745 := by
  decide +kernel
/-- Cell 13 at j = 2168: u = 3235 + 2168*16384 = 35523747, B = 20461678354, arrivals 139/185. -/
theorem cell13_arrivals :
    iter 139 20461678354 = 1 ∧ iter 185 184155105185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20461678354 ↔ P 184155105185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 184, value 2. -/
theorem cell13_meet : iter 184 20461678354 = iter 184 184155105185 := by
  decide +kernel
/-- Cell 14 at j = 2168: u = 11427 + 2168*32768 = 71052451, B = 40926211858, arrivals 167/140. -/
theorem cell14_arrivals :
    iter 167 40926211858 = 1 ∧ iter 140 368335906721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40926211858 ↔ P 368335906721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 40926211858 ≠ iter k 368335906721 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2168: u = 27811 + 2168*131072 = 284191907, B = 163694538514, arrivals 142/142. -/
theorem cell16_arrivals :
    iter 142 163694538514 = 1 ∧ iter 142 1473250846625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163694538514 ↔ P 1473250846625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 47, value 12166643. -/
theorem cell16_meet : iter 47 163694538514 = iter 47 1473250846625 := by
  decide +kernel
/-- Cell 17 at j = 2168: u = 224419 + 2168*262144 = 568552611, B = 327486304018, arrivals 170/162. -/
theorem cell17_arrivals :
    iter 170 327486304018 = 1 ∧ iter 162 2947376736161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327486304018 ↔ P 2947376736161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 169, value 2. -/
theorem cell17_meet : iter 169 327486304018 = iter 169 2947376736161 := by
  decide +kernel
/-- Cell 18 at j = 2168: u = 93347 + 2168*524288 = 1136749731, B = 654767845138, arrivals 109/190. -/
theorem cell18_arrivals :
    iter 109 654767845138 = 1 ∧ iter 190 5892910606241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 654767845138 ↔ P 5892910606241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 654767845138 ≠ iter k 5892910606241 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2168: u = 409824419 + 2168*452984832 = 982480940195, B = 565909021552402, arrivals 230/230. -/
theorem cell28_arrivals :
    iter 230 565909021552402 = 1 ∧ iter 230 5093181193971617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565909021552402 ↔ P 5093181193971617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 69, value 21931688. -/
theorem cell28_meet : iter 69 565909021552402 = iter 69 5093181193971617 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2168: [0, 3, 4, 10, 11, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2497618 ≠ iter k 22478561 ∧
    iter k 19986706 ≠ iter k 179880353 ∧
    iter k 39971602 ≠ iter k 359744417 ∧
    iter k 2557570834 ≠ iter k 23018137505 ∧
    iter k 5115637522 ≠ iter k 46040737697 ∧
    iter k 40926211858 ≠ iter k 368335906721 ∧
    iter k 654767845138 ≠ iter k 5892910606241 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2168

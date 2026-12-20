set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 140.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 140, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 140 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 140.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ140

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










/-- Cell 0 at j = 140: u = 0 + 140*2 = 280, B = 161362, arrivals 138/119. -/
theorem cell0_arrivals :
    iter 138 161362 = 1 ∧ iter 119 1452257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161362 ↔ P 1452257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 161362 ≠ iter k 1452257 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 140: u = 1 + 140*4 = 561, B = 323218, arrivals 139/185. -/
theorem cell1_arrivals :
    iter 139 323218 = 1 ∧ iter 185 2908961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323218 ↔ P 2908961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 184, value 2. -/
theorem cell1_meet : iter 184 323218 = iter 184 2908961 := by
  decide +kernel
/-- Cell 2 at j = 140: u = 7 + 140*8 = 1127, B = 649234, arrivals 83/67. -/
theorem cell2_arrivals :
    iter 83 649234 = 1 ∧ iter 67 5843105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 649234 ↔ P 5843105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 82, value 2. -/
theorem cell2_meet : iter 82 649234 = iter 82 5843105 := by
  decide +kernel
/-- Cell 3 at j = 140: u = 11 + 140*16 = 2251, B = 1296658, arrivals 160/160. -/
theorem cell3_arrivals :
    iter 160 1296658 = 1 ∧ iter 160 11669921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1296658 ↔ P 11669921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 65, value 5276. -/
theorem cell3_meet : iter 65 1296658 = iter 65 11669921 := by
  decide +kernel
/-- Cell 4 at j = 140: u = 19 + 140*32 = 4499, B = 2591506, arrivals 66/66. -/
theorem cell4_arrivals :
    iter 66 2591506 = 1 ∧ iter 66 23323553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2591506 ↔ P 23323553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 43, value 344. -/
theorem cell4_meet : iter 43 2591506 = iter 43 23323553 := by
  decide +kernel
/-- Cell 5 at j = 140: u = 3 + 140*64 = 8963, B = 5162770, arrivals 86/86. -/
theorem cell5_arrivals :
    iter 86 5162770 = 1 ∧ iter 86 46464929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5162770 ↔ P 46464929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 77618. -/
theorem cell5_meet : iter 33 5162770 = iter 33 46464929 := by
  decide +kernel
/-- Cell 6 at j = 140: u = 99 + 140*128 = 18019, B = 10379026, arrivals 68/68. -/
theorem cell6_arrivals :
    iter 68 10379026 = 1 ∧ iter 68 93411233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10379026 ↔ P 93411233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 584480. -/
theorem cell6_meet : iter 20 10379026 = iter 20 93411233 := by
  decide +kernel
/-- Cell 7 at j = 140: u = 35 + 140*256 = 35875, B = 20664082, arrivals 56/56. -/
theorem cell7_arrivals :
    iter 56 20664082 = 1 ∧ iter 56 185976737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20664082 ↔ P 185976737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 2068742. -/
theorem cell7_meet : iter 16 20664082 = iter 16 185976737 := by
  decide +kernel
/-- Cell 8 at j = 140: u = 419 + 140*512 = 72099, B = 41529106, arrivals 138/70. -/
theorem cell8_arrivals :
    iter 138 41529106 = 1 ∧ iter 70 373761953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41529106 ↔ P 373761953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 137, value 2. -/
theorem cell8_meet : iter 137 41529106 = iter 137 373761953 := by
  decide +kernel
/-- Cell 9 at j = 140: u = 675 + 140*1024 = 144035, B = 82964242, arrivals 166/166. -/
theorem cell9_arrivals :
    iter 166 82964242 = 1 ∧ iter 166 746678177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82964242 ↔ P 746678177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 39, value 526196. -/
theorem cell9_meet : iter 39 82964242 = iter 39 746678177 := by
  decide +kernel
/-- Cell 10 at j = 140: u = 163 + 140*2048 = 286883, B = 165244690, arrivals 91/167. -/
theorem cell10_arrivals :
    iter 91 165244690 = 1 ∧ iter 167 1487202209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165244690 ↔ P 1487202209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 165244690 = iter 166 1487202209 := by
  decide +kernel
/-- Cell 11 at j = 140: u = 1187 + 140*4096 = 574627, B = 330985234, arrivals 141/214. -/
theorem cell11_arrivals :
    iter 141 330985234 = 1 ∧ iter 214 2978867105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330985234 ↔ P 2978867105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 330985234 ≠ iter k 2978867105 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 140: u = 7331 + 140*8192 = 1154211, B = 664825618, arrivals 77/150. -/
theorem cell12_arrivals :
    iter 77 664825618 = 1 ∧ iter 150 5983430561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 664825618 ↔ P 5983430561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 664825618 ≠ iter k 5983430561 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 140: u = 3235 + 140*16384 = 2296995, B = 1323069202, arrivals 132/189. -/
theorem cell13_arrivals :
    iter 132 1323069202 = 1 ∧ iter 189 11907622817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1323069202 ↔ P 11907622817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1323069202 ≠ iter k 11907622817 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 140: u = 11427 + 140*32768 = 4598947, B = 2648993554, arrivals 236/217. -/
theorem cell14_arrivals :
    iter 236 2648993554 = 1 ∧ iter 217 23840941985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2648993554 ↔ P 23840941985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 2648993554 ≠ iter k 23840941985 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 140: u = 27811 + 140*131072 = 18377891, B = 10585665298, arrivals 100/154. -/
theorem cell16_arrivals :
    iter 100 10585665298 = 1 ∧ iter 154 95270987681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10585665298 ↔ P 95270987681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 153, value 2. -/
theorem cell16_meet : iter 153 10585665298 = iter 153 95270987681 := by
  decide +kernel
/-- Cell 17 at j = 140: u = 224419 + 140*262144 = 36924579, B = 21268557586, arrivals 136/131. -/
theorem cell17_arrivals :
    iter 136 21268557586 = 1 ∧ iter 131 191417018273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21268557586 ↔ P 191417018273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 21268557586 ≠ iter k 191417018273 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 140: u = 93347 + 140*524288 = 73493667, B = 42332352274, arrivals 83/164. -/
theorem cell18_arrivals :
    iter 83 42332352274 = 1 ∧ iter 164 380991170465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42332352274 ↔ P 380991170465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 42332352274 ≠ iter k 380991170465 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 140: u = 409824419 + 140*452984832 = 63827700899, B = 36764755717906, arrivals 226/169. -/
theorem cell28_arrivals :
    iter 226 36764755717906 = 1 ∧ iter 169 330882801461153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36764755717906 ↔ P 330882801461153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 36764755717906 ≠ iter k 330882801461153 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 140: [0, 11, 12, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 161362 ≠ iter k 1452257 ∧
    iter k 330985234 ≠ iter k 2978867105 ∧
    iter k 664825618 ≠ iter k 5983430561 ∧
    iter k 1323069202 ≠ iter k 11907622817 ∧
    iter k 2648993554 ≠ iter k 23840941985 ∧
    iter k 21268557586 ≠ iter k 191417018273 ∧
    iter k 42332352274 ≠ iter k 380991170465 ∧
    iter k 36764755717906 ≠ iter k 330882801461153 :=
  ⟨cell0_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ140

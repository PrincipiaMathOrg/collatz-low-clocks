set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4003.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4003, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4003 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4003.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4003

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










/-- Cell 0 at j = 4003: u = 0 + 4003*2 = 8006, B = 4611538, arrivals 73/146. -/
theorem cell0_arrivals :
    iter 73 4611538 = 1 ∧ iter 146 41503841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4611538 ↔ P 41503841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4611538 ≠ iter k 41503841 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4003: u = 1 + 4003*4 = 16013, B = 9223570, arrivals 193/120. -/
theorem cell1_arrivals :
    iter 193 9223570 = 1 ∧ iter 120 83012129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9223570 ↔ P 83012129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9223570 ≠ iter k 83012129 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4003: u = 7 + 4003*8 = 32031, B = 18449938, arrivals 121/213. -/
theorem cell2_arrivals :
    iter 121 18449938 = 1 ∧ iter 213 166049441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18449938 ↔ P 166049441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 212, value 2. -/
theorem cell2_meet : iter 212 18449938 = iter 212 166049441 := by
  decide +kernel
/-- Cell 3 at j = 4003: u = 11 + 4003*16 = 64059, B = 36898066, arrivals 130/125. -/
theorem cell3_arrivals :
    iter 130 36898066 = 1 ∧ iter 125 332082593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36898066 ↔ P 332082593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36898066 ≠ iter k 332082593 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4003: u = 19 + 4003*32 = 128115, B = 73794322, arrivals 77/150. -/
theorem cell4_arrivals :
    iter 77 73794322 = 1 ∧ iter 150 664148897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73794322 ↔ P 664148897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 73794322 ≠ iter k 664148897 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4003: u = 3 + 4003*64 = 256195, B = 147568402, arrivals 216/143. -/
theorem cell5_arrivals :
    iter 216 147568402 = 1 ∧ iter 143 1328115617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147568402 ↔ P 1328115617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 147568402 ≠ iter k 1328115617 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4003: u = 99 + 4003*128 = 512483, B = 295190290, arrivals 152/133. -/
theorem cell6_arrivals :
    iter 152 295190290 = 1 ∧ iter 133 2656712609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295190290 ↔ P 2656712609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 295190290 ≠ iter k 2656712609 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4003: u = 35 + 4003*256 = 1024803, B = 590286610, arrivals 145/80. -/
theorem cell7_arrivals :
    iter 145 590286610 = 1 ∧ iter 80 5312579489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590286610 ↔ P 5312579489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 590286610 ≠ iter k 5312579489 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4003: u = 419 + 4003*512 = 2049955, B = 1180774162, arrivals 135/146. -/
theorem cell8_arrivals :
    iter 135 1180774162 = 1 ∧ iter 146 10626967457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1180774162 ↔ P 10626967457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1180774162 ≠ iter k 10626967457 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4003: u = 675 + 4003*1024 = 4099747, B = 2361454354, arrivals 128/231. -/
theorem cell9_arrivals :
    iter 128 2361454354 = 1 ∧ iter 231 21253089185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2361454354 ↔ P 21253089185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2361454354 ≠ iter k 21253089185 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4003: u = 163 + 4003*2048 = 8198307, B = 4722224914, arrivals 148/148. -/
theorem cell10_arrivals :
    iter 148 4722224914 = 1 ∧ iter 148 42500024225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4722224914 ↔ P 42500024225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 46, value 18952958. -/
theorem cell10_meet : iter 46 4722224914 = iter 46 42500024225 := by
  decide +kernel
/-- Cell 11 at j = 4003: u = 1187 + 4003*4096 = 16397475, B = 9444945682, arrivals 203/241. -/
theorem cell11_arrivals :
    iter 203 9444945682 = 1 ∧ iter 241 85004511137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9444945682 ↔ P 85004511137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 240, value 2. -/
theorem cell11_meet : iter 240 9444945682 = iter 240 85004511137 := by
  decide +kernel
/-- Cell 12 at j = 4003: u = 7331 + 4003*8192 = 32799907, B = 18892746514, arrivals 134/234. -/
theorem cell12_arrivals :
    iter 134 18892746514 = 1 ∧ iter 234 170034718625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18892746514 ↔ P 170034718625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 233, value 2. -/
theorem cell12_meet : iter 233 18892746514 = iter 233 170034718625 := by
  decide +kernel
/-- Cell 13 at j = 4003: u = 3235 + 4003*16384 = 65588387, B = 37778910994, arrivals 151/243. -/
theorem cell13_arrivals :
    iter 151 37778910994 = 1 ∧ iter 243 340010198945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37778910994 ↔ P 340010198945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 242, value 2. -/
theorem cell13_meet : iter 242 37778910994 = iter 242 340010198945 := by
  decide +kernel
/-- Cell 14 at j = 4003: u = 11427 + 4003*32768 = 131181731, B = 75560677138, arrivals 87/136. -/
theorem cell14_arrivals :
    iter 87 75560677138 = 1 ∧ iter 136 680046094241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75560677138 ↔ P 680046094241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 75560677138 ≠ iter k 680046094241 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4003: u = 27811 + 4003*131072 = 524709027, B = 302232399634, arrivals 181/181. -/
theorem cell16_arrivals :
    iter 181 302232399634 = 1 ∧ iter 181 2720091596705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302232399634 ↔ P 2720091596705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 897526865. -/
theorem cell16_meet : iter 29 302232399634 = iter 29 2720091596705 := by
  decide +kernel
/-- Cell 17 at j = 4003: u = 224419 + 4003*262144 = 1049586851, B = 604562026258, arrivals 171/247. -/
theorem cell17_arrivals :
    iter 171 604562026258 = 1 ∧ iter 247 5441058236321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604562026258 ↔ P 5441058236321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 246, value 2. -/
theorem cell17_meet : iter 246 604562026258 = iter 246 5441058236321 := by
  decide +kernel
/-- Cell 18 at j = 4003: u = 93347 + 4003*524288 = 2098818211, B = 1208919289618, arrivals 91/248. -/
theorem cell18_arrivals :
    iter 91 1208919289618 = 1 ∧ iter 248 10880273606561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1208919289618 ↔ P 10880273606561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1208919289618 ≠ iter k 10880273606561 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4003: u = 409824419 + 4003*452984832 = 1813708106915, B = 1044695869583122, arrivals 215/215. -/
theorem cell28_arrivals :
    iter 215 1044695869583122 = 1 ∧ iter 215 9402262826248097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1044695869583122 ↔ P 9402262826248097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 115, value 1462475. -/
theorem cell28_meet : iter 115 1044695869583122 = iter 115 9402262826248097 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 4003: [0, 1, 3, 4, 5, 6, 7, 8, 9, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4611538 ≠ iter k 41503841 ∧
    iter k 9223570 ≠ iter k 83012129 ∧
    iter k 36898066 ≠ iter k 332082593 ∧
    iter k 73794322 ≠ iter k 664148897 ∧
    iter k 147568402 ≠ iter k 1328115617 ∧
    iter k 295190290 ≠ iter k 2656712609 ∧
    iter k 590286610 ≠ iter k 5312579489 ∧
    iter k 1180774162 ≠ iter k 10626967457 ∧
    iter k 2361454354 ≠ iter k 21253089185 ∧
    iter k 75560677138 ≠ iter k 680046094241 ∧
    iter k 1208919289618 ≠ iter k 10880273606561 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4003

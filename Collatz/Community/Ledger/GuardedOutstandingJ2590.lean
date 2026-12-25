set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2590.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2590, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2590 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2590.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2590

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










/-- Cell 0 at j = 2590: u = 0 + 2590*2 = 5180, B = 2983762, arrivals 82/82. -/
theorem cell0_arrivals :
    iter 82 2983762 = 1 ∧ iter 82 26853857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2983762 ↔ P 26853857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 26, value 637976. -/
theorem cell0_meet : iter 26 2983762 = iter 26 26853857 := by
  decide +kernel
/-- Cell 1 at j = 2590: u = 1 + 2590*4 = 10361, B = 5968018, arrivals 94/94. -/
theorem cell1_arrivals :
    iter 94 5968018 = 1 ∧ iter 94 53712161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5968018 ↔ P 53712161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 36, value 11216. -/
theorem cell1_meet : iter 36 5968018 = iter 36 53712161 := by
  decide +kernel
/-- Cell 2 at j = 2590: u = 7 + 2590*8 = 20727, B = 11938834, arrivals 111/225. -/
theorem cell2_arrivals :
    iter 111 11938834 = 1 ∧ iter 225 107449505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11938834 ↔ P 107449505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 224, value 2. -/
theorem cell2_meet : iter 224 11938834 = iter 224 107449505 := by
  decide +kernel
/-- Cell 3 at j = 2590: u = 11 + 2590*16 = 41451, B = 23875858, arrivals 85/85. -/
theorem cell3_arrivals :
    iter 85 23875858 = 1 ∧ iter 85 214882721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23875858 ↔ P 214882721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 23, value 4537802. -/
theorem cell3_meet : iter 23 23875858 = iter 23 214882721 := by
  decide +kernel
/-- Cell 4 at j = 2590: u = 19 + 2590*32 = 82899, B = 47749906, arrivals 113/170. -/
theorem cell4_arrivals :
    iter 113 47749906 = 1 ∧ iter 170 429749153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47749906 ↔ P 429749153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 47749906 ≠ iter k 429749153 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2590: u = 3 + 2590*64 = 165763, B = 95479570, arrivals 87/87. -/
theorem cell5_arrivals :
    iter 87 95479570 = 1 ∧ iter 87 859316129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95479570 ↔ P 859316129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 72, value 38. -/
theorem cell5_meet : iter 72 95479570 = iter 72 859316129 := by
  decide +kernel
/-- Cell 6 at j = 2590: u = 99 + 2590*128 = 331619, B = 191012626, arrivals 167/88. -/
theorem cell6_arrivals :
    iter 167 191012626 = 1 ∧ iter 88 1719113633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191012626 ↔ P 1719113633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 191012626 ≠ iter k 1719113633 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2590: u = 35 + 2590*256 = 663075, B = 381931282, arrivals 192/89. -/
theorem cell7_arrivals :
    iter 192 381931282 = 1 ∧ iter 89 3437381537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381931282 ↔ P 3437381537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 381931282 ≠ iter k 3437381537 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2590: u = 419 + 2590*512 = 1326499, B = 764063506, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 764063506 = 1 ∧ iter 117 6876571553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 764063506 ↔ P 6876571553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 86054204. -/
theorem cell8_meet : iter 19 764063506 = iter 19 6876571553 := by
  decide +kernel
/-- Cell 9 at j = 2590: u = 675 + 2590*1024 = 2652835, B = 1528033042, arrivals 175/148. -/
theorem cell9_arrivals :
    iter 175 1528033042 = 1 ∧ iter 148 13752297377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1528033042 ↔ P 13752297377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1528033042 ≠ iter k 13752297377 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2590: u = 163 + 2590*2048 = 5304483, B = 3055382290, arrivals 92/157. -/
theorem cell10_arrivals :
    iter 92 3055382290 = 1 ∧ iter 157 27498440609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3055382290 ↔ P 27498440609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3055382290 ≠ iter k 27498440609 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2590: u = 1187 + 2590*4096 = 10609827, B = 6111260434, arrivals 234/196. -/
theorem cell11_arrivals :
    iter 234 6111260434 = 1 ∧ iter 196 55001343905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6111260434 ↔ P 55001343905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 233, value 2. -/
theorem cell11_meet : iter 233 6111260434 = iter 233 55001343905 := by
  decide +kernel
/-- Cell 12 at j = 2590: u = 7331 + 2590*8192 = 21224611, B = 12225376018, arrivals 197/235. -/
theorem cell12_arrivals :
    iter 197 12225376018 = 1 ∧ iter 235 110028384161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12225376018 ↔ P 110028384161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 234, value 2. -/
theorem cell12_meet : iter 234 12225376018 = iter 234 110028384161 := by
  decide +kernel
/-- Cell 13 at j = 2590: u = 3235 + 2590*16384 = 42437795, B = 24444170002, arrivals 198/320. -/
theorem cell13_arrivals :
    iter 198 24444170002 = 1 ∧ iter 320 219997530017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24444170002 ↔ P 219997530017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 319, value 2. -/
theorem cell13_meet : iter 319 24444170002 = iter 319 219997530017 := by
  decide +kernel
/-- Cell 14 at j = 2590: u = 11427 + 2590*32768 = 84880547, B = 48891195154, arrivals 180/191. -/
theorem cell14_arrivals :
    iter 180 48891195154 = 1 ∧ iter 191 440020756385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48891195154 ↔ P 440020756385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 48891195154 ≠ iter k 440020756385 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2590: u = 27811 + 2590*131072 = 339504291, B = 195554471698, arrivals 193/177. -/
theorem cell16_arrivals :
    iter 193 195554471698 = 1 ∧ iter 177 1759990245281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195554471698 ↔ P 1759990245281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 192, value 2. -/
theorem cell16_meet : iter 192 195554471698 = iter 192 1759990245281 := by
  decide +kernel
/-- Cell 17 at j = 2590: u = 224419 + 2590*262144 = 679177379, B = 391206170386, arrivals 183/248. -/
theorem cell17_arrivals :
    iter 183 391206170386 = 1 ∧ iter 248 3520855533473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391206170386 ↔ P 3520855533473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 391206170386 ≠ iter k 3520855533473 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2590: u = 93347 + 2590*524288 = 1357999267, B = 782207577874, arrivals 179/306. -/
theorem cell18_arrivals :
    iter 179 782207577874 = 1 ∧ iter 306 7039868200865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 782207577874 ↔ P 7039868200865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 782207577874 ≠ iter k 7039868200865 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2590: u = 409824419 + 2590*452984832 = 1173640539299, B = 676016950636306, arrivals 254/273. -/
theorem cell28_arrivals :
    iter 254 676016950636306 = 1 ∧ iter 273 6084152555726753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 676016950636306 ↔ P 6084152555726753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 676016950636306 ≠ iter k 6084152555726753 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2590: [4, 6, 7, 9, 10, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 47749906 ≠ iter k 429749153 ∧
    iter k 191012626 ≠ iter k 1719113633 ∧
    iter k 381931282 ≠ iter k 3437381537 ∧
    iter k 1528033042 ≠ iter k 13752297377 ∧
    iter k 3055382290 ≠ iter k 27498440609 ∧
    iter k 48891195154 ≠ iter k 440020756385 ∧
    iter k 391206170386 ≠ iter k 3520855533473 ∧
    iter k 782207577874 ≠ iter k 7039868200865 ∧
    iter k 676016950636306 ≠ iter k 6084152555726753 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2590

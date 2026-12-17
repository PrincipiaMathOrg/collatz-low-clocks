set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 46.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 46, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 46 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 46.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ46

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










/-- Cell 0 at j = 46: u = 0 + 46*2 = 92, B = 53074, arrivals 100/54. -/
theorem cell0_arrivals :
    iter 100 53074 = 1 ∧ iter 54 477665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53074 ↔ P 477665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 99, value 2. -/
theorem cell0_meet : iter 99 53074 = iter 99 477665 := by
  decide +kernel
/-- Cell 1 at j = 46: u = 1 + 46*4 = 185, B = 106642, arrivals 50/50. -/
theorem cell1_arrivals :
    iter 50 106642 = 1 ∧ iter 50 959777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106642 ↔ P 959777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 38, value 452. -/
theorem cell1_meet : iter 38 106642 = iter 38 959777 := by
  decide +kernel
/-- Cell 2 at j = 46: u = 7 + 46*8 = 375, B = 216082, arrivals 121/159. -/
theorem cell2_arrivals :
    iter 121 216082 = 1 ∧ iter 159 1944737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216082 ↔ P 1944737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 216082 = iter 158 1944737 := by
  decide +kernel
/-- Cell 3 at j = 46: u = 11 + 46*16 = 747, B = 430354, arrivals 179/68. -/
theorem cell3_arrivals :
    iter 179 430354 = 1 ∧ iter 68 3873185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430354 ↔ P 3873185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 430354 ≠ iter k 3873185 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 46: u = 19 + 46*32 = 1491, B = 858898, arrivals 142/142. -/
theorem cell4_arrivals :
    iter 142 858898 = 1 ∧ iter 142 7730081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 858898 ↔ P 7730081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 76, value 47. -/
theorem cell4_meet : iter 76 858898 = iter 76 7730081 := by
  decide +kernel
/-- Cell 5 at j = 46: u = 3 + 46*64 = 2947, B = 1697554, arrivals 86/86. -/
theorem cell5_arrivals :
    iter 86 1697554 = 1 ∧ iter 86 15277985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1697554 ↔ P 15277985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 161318. -/
theorem cell5_meet : iter 24 1697554 = iter 24 15277985 := by
  decide +kernel
/-- Cell 6 at j = 46: u = 99 + 46*128 = 5987, B = 3448594, arrivals 182/182. -/
theorem cell6_arrivals :
    iter 182 3448594 = 1 ∧ iter 182 31037345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3448594 ↔ P 31037345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 89, value 1334. -/
theorem cell6_meet : iter 89 3448594 = iter 89 31037345 := by
  decide +kernel
/-- Cell 7 at j = 46: u = 35 + 46*256 = 11811, B = 6803218, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 6803218 = 1 ∧ iter 88 61228961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6803218 ↔ P 61228961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 26, value 53876. -/
theorem cell7_meet : iter 26 6803218 = iter 26 61228961 := by
  decide +kernel
/-- Cell 8 at j = 46: u = 419 + 46*512 = 23971, B = 13807378, arrivals 73/73. -/
theorem cell8_arrivals :
    iter 73 13807378 = 1 ∧ iter 73 124266401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13807378 ↔ P 124266401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 1555085. -/
theorem cell8_meet : iter 19 13807378 = iter 19 124266401 := by
  decide +kernel
/-- Cell 9 at j = 46: u = 675 + 46*1024 = 47779, B = 27520786, arrivals 93/223. -/
theorem cell9_arrivals :
    iter 93 27520786 = 1 ∧ iter 223 247687073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27520786 ↔ P 247687073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 222, value 2. -/
theorem cell9_meet : iter 222 27520786 = iter 222 247687073 := by
  decide +kernel
/-- Cell 10 at j = 46: u = 163 + 46*2048 = 94371, B = 54357778, arrivals 121/140. -/
theorem cell10_arrivals :
    iter 121 54357778 = 1 ∧ iter 140 489220001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54357778 ↔ P 489220001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 54357778 ≠ iter k 489220001 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 46: u = 1187 + 46*4096 = 189603, B = 109211410, arrivals 60/149. -/
theorem cell11_arrivals :
    iter 60 109211410 = 1 ∧ iter 149 982902689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109211410 ↔ P 982902689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 109211410 ≠ iter k 982902689 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 46: u = 7331 + 46*8192 = 384163, B = 221277970, arrivals 123/177. -/
theorem cell12_arrivals :
    iter 123 221277970 = 1 ∧ iter 177 1991501729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221277970 ↔ P 1991501729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 221277970 = iter 176 1991501729 := by
  decide +kernel
/-- Cell 13 at j = 46: u = 3235 + 46*16384 = 756899, B = 435973906, arrivals 97/97. -/
theorem cell13_arrivals :
    iter 97 435973906 = 1 ∧ iter 97 3923765153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435973906 ↔ P 3923765153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 37, value 3686843. -/
theorem cell13_meet : iter 37 435973906 = iter 37 3923765153 := by
  decide +kernel
/-- Cell 14 at j = 46: u = 11427 + 46*32768 = 1518755, B = 874802962, arrivals 125/236. -/
theorem cell14_arrivals :
    iter 125 874802962 = 1 ∧ iter 236 7873226657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 874802962 ↔ P 7873226657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 874802962 ≠ iter k 7873226657 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 46: u = 27811 + 46*131072 = 6057123, B = 3488902930, arrivals 127/173. -/
theorem cell16_arrivals :
    iter 127 3488902930 = 1 ∧ iter 173 31400126369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3488902930 ↔ P 31400126369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2. -/
theorem cell16_meet : iter 172 3488902930 = iter 172 31400126369 := by
  decide +kernel
/-- Cell 17 at j = 46: u = 224419 + 46*262144 = 12283043, B = 7075032850, arrivals 136/212. -/
theorem cell17_arrivals :
    iter 136 7075032850 = 1 ∧ iter 212 63675295649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7075032850 ↔ P 63675295649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 211, value 2. -/
theorem cell17_meet : iter 211 7075032850 = iter 211 63675295649 := by
  decide +kernel
/-- Cell 18 at j = 46: u = 93347 + 46*524288 = 24210595, B = 13945302802, arrivals 148/129. -/
theorem cell18_arrivals :
    iter 148 13945302802 = 1 ∧ iter 129 125507725217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13945302802 ↔ P 125507725217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 13945302802 ≠ iter k 125507725217 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 46: u = 409824419 + 46*452984832 = 21247126691, B = 12238344974098, arrivals 207/221. -/
theorem cell28_arrivals :
    iter 207 12238344974098 = 1 ∧ iter 221 110145104766881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12238344974098 ↔ P 110145104766881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 220, value 2. -/
theorem cell28_meet : iter 220 12238344974098 = iter 220 110145104766881 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 46: [3, 10, 11, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 430354 ≠ iter k 3873185 ∧
    iter k 54357778 ≠ iter k 489220001 ∧
    iter k 109211410 ≠ iter k 982902689 ∧
    iter k 874802962 ≠ iter k 7873226657 ∧
    iter k 13945302802 ≠ iter k 125507725217 :=
  ⟨cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ46

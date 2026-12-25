set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2421.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2421, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2421 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2421.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2421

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










/-- Cell 0 at j = 2421: u = 0 + 2421*2 = 4842, B = 2789074, arrivals 112/93. -/
theorem cell0_arrivals :
    iter 112 2789074 = 1 ∧ iter 93 25101665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2789074 ↔ P 25101665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2789074 ≠ iter k 25101665 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2421: u = 1 + 2421*4 = 9685, B = 5578642, arrivals 140/94. -/
theorem cell1_arrivals :
    iter 140 5578642 = 1 ∧ iter 94 50207777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5578642 ↔ P 50207777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 139, value 2. -/
theorem cell1_meet : iter 139 5578642 = iter 139 50207777 := by
  decide +kernel
/-- Cell 2 at j = 2421: u = 7 + 2421*8 = 19375, B = 11160082, arrivals 95/133. -/
theorem cell2_arrivals :
    iter 95 11160082 = 1 ∧ iter 133 100440737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11160082 ↔ P 100440737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 132, value 2. -/
theorem cell2_meet : iter 132 11160082 = iter 132 100440737 := by
  decide +kernel
/-- Cell 3 at j = 2421: u = 11 + 2421*16 = 38747, B = 22318354, arrivals 172/145. -/
theorem cell3_arrivals :
    iter 172 22318354 = 1 ∧ iter 145 200865185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22318354 ↔ P 200865185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22318354 ≠ iter k 200865185 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2421: u = 19 + 2421*32 = 77491, B = 44634898, arrivals 173/154. -/
theorem cell4_arrivals :
    iter 173 44634898 = 1 ∧ iter 154 401714081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44634898 ↔ P 401714081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 44634898 ≠ iter k 401714081 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2421: u = 3 + 2421*64 = 154947, B = 89249554, arrivals 98/98. -/
theorem cell5_arrivals :
    iter 98 89249554 = 1 ∧ iter 98 803245985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89249554 ↔ P 803245985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 79, value 200. -/
theorem cell5_meet : iter 79 89249554 = iter 79 803245985 := by
  decide +kernel
/-- Cell 6 at j = 2421: u = 99 + 2421*128 = 309987, B = 178552594, arrivals 156/129. -/
theorem cell6_arrivals :
    iter 156 178552594 = 1 ∧ iter 129 1606973345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178552594 ↔ P 1606973345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 178552594 ≠ iter k 1606973345 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2421: u = 35 + 2421*256 = 619811, B = 357011218, arrivals 222/100. -/
theorem cell7_arrivals :
    iter 222 357011218 = 1 ∧ iter 100 3213100961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357011218 ↔ P 3213100961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 221, value 2. -/
theorem cell7_meet : iter 221 357011218 = iter 221 3213100961 := by
  decide +kernel
/-- Cell 8 at j = 2421: u = 419 + 2421*512 = 1239971, B = 714223378, arrivals 131/204. -/
theorem cell8_arrivals :
    iter 131 714223378 = 1 ∧ iter 204 6428010401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 714223378 ↔ P 6428010401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 714223378 ≠ iter k 6428010401 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2421: u = 675 + 2421*1024 = 2479779, B = 1428352786, arrivals 205/205. -/
theorem cell9_arrivals :
    iter 205 1428352786 = 1 ∧ iter 205 12855175073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1428352786 ↔ P 12855175073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 33, value 21473705. -/
theorem cell9_meet : iter 33 1428352786 = iter 33 12855175073 := by
  decide +kernel
/-- Cell 10 at j = 2421: u = 163 + 2421*2048 = 4958371, B = 2856021778, arrivals 103/130. -/
theorem cell10_arrivals :
    iter 103 2856021778 = 1 ∧ iter 130 25704196001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2856021778 ↔ P 25704196001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2856021778 ≠ iter k 25704196001 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2421: u = 1187 + 2421*4096 = 9917603, B = 5712539410, arrivals 134/215. -/
theorem cell11_arrivals :
    iter 134 5712539410 = 1 ∧ iter 215 51412854689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5712539410 ↔ P 51412854689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5712539410 ≠ iter k 51412854689 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2421: u = 7331 + 2421*8192 = 19840163, B = 11427933970, arrivals 284/208. -/
theorem cell12_arrivals :
    iter 284 11427933970 = 1 ∧ iter 208 102851405729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11427933970 ↔ P 102851405729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 283, value 2. -/
theorem cell12_meet : iter 283 11427933970 = iter 283 102851405729 := by
  decide +kernel
/-- Cell 13 at j = 2421: u = 3235 + 2421*16384 = 39668899, B = 22849285906, arrivals 117/117. -/
theorem cell13_arrivals :
    iter 117 22849285906 = 1 ∧ iter 117 205643573153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22849285906 ↔ P 205643573153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 34, value 19084097. -/
theorem cell13_meet : iter 34 22849285906 = iter 34 205643573153 := by
  decide +kernel
/-- Cell 14 at j = 2421: u = 11427 + 2421*32768 = 79342755, B = 45701426962, arrivals 134/275. -/
theorem cell14_arrivals :
    iter 134 45701426962 = 1 ∧ iter 275 411312842657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45701426962 ↔ P 411312842657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 45701426962 ≠ iter k 411312842657 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2421: u = 27811 + 2421*131072 = 317353123, B = 182795398930, arrivals 220/158. -/
theorem cell16_arrivals :
    iter 220 182795398930 = 1 ∧ iter 158 1645158590369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182795398930 ↔ P 1645158590369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 219, value 2. -/
theorem cell16_meet : iter 219 182795398930 = iter 219 1645158590369 := by
  decide +kernel
/-- Cell 17 at j = 2421: u = 224419 + 2421*262144 = 634875043, B = 365688024850, arrivals 221/167. -/
theorem cell17_arrivals :
    iter 221 365688024850 = 1 ∧ iter 167 3291192223649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365688024850 ↔ P 3291192223649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 220, value 2. -/
theorem cell17_meet : iter 220 365688024850 = iter 220 3291192223649 := by
  decide +kernel
/-- Cell 18 at j = 2421: u = 93347 + 2421*524288 = 1269394595, B = 731171286802, arrivals 222/111. -/
theorem cell18_arrivals :
    iter 222 731171286802 = 1 ∧ iter 111 6580541581217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 731171286802 ↔ P 6580541581217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 731171286802 ≠ iter k 6580541581217 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2421: u = 409824419 + 2421*452984832 = 1097086102691, B = 631921595150098, arrivals 192/238. -/
theorem cell28_arrivals :
    iter 192 631921595150098 = 1 ∧ iter 238 5687294356350881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 631921595150098 ↔ P 5687294356350881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 237, value 2. -/
theorem cell28_meet : iter 237 631921595150098 = iter 237 5687294356350881 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2421: [0, 3, 4, 6, 8, 10, 11, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2789074 ≠ iter k 25101665 ∧
    iter k 22318354 ≠ iter k 200865185 ∧
    iter k 44634898 ≠ iter k 401714081 ∧
    iter k 178552594 ≠ iter k 1606973345 ∧
    iter k 714223378 ≠ iter k 6428010401 ∧
    iter k 2856021778 ≠ iter k 25704196001 ∧
    iter k 5712539410 ≠ iter k 51412854689 ∧
    iter k 45701426962 ≠ iter k 411312842657 ∧
    iter k 731171286802 ≠ iter k 6580541581217 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2421

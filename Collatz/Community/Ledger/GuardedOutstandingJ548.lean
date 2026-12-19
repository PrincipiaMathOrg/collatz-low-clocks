set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 548.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 548, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 548 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 548.  For the 1 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ548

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










/-- Cell 0 at j = 548: u = 0 + 548*2 = 1096, B = 631378, arrivals 70/86. -/
theorem cell0_arrivals :
    iter 70 631378 = 1 ∧ iter 86 5682401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 631378 ↔ P 5682401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 85, value 2. -/
theorem cell0_meet : iter 85 631378 = iter 85 5682401 := by
  decide +kernel
/-- Cell 1 at j = 548: u = 1 + 548*4 = 2193, B = 1263250, arrivals 57/95. -/
theorem cell1_arrivals :
    iter 57 1263250 = 1 ∧ iter 95 11369249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1263250 ↔ P 11369249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 94, value 2. -/
theorem cell1_meet : iter 94 1263250 = iter 94 11369249 := by
  decide +kernel
/-- Cell 2 at j = 548: u = 7 + 548*8 = 4391, B = 2529298, arrivals 88/104. -/
theorem cell2_arrivals :
    iter 88 2529298 = 1 ∧ iter 104 22763681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2529298 ↔ P 22763681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 103, value 2. -/
theorem cell2_meet : iter 103 2529298 = iter 103 22763681 := by
  decide +kernel
/-- Cell 3 at j = 548: u = 11 + 548*16 = 8779, B = 5056786, arrivals 181/97. -/
theorem cell3_arrivals :
    iter 181 5056786 = 1 ∧ iter 97 45511073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5056786 ↔ P 45511073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 180, value 2. -/
theorem cell3_meet : iter 180 5056786 = iter 180 45511073 := by
  decide +kernel
/-- Cell 4 at j = 548: u = 19 + 548*32 = 17555, B = 10111762, arrivals 144/144. -/
theorem cell4_arrivals :
    iter 144 10111762 = 1 ∧ iter 144 91005857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10111762 ↔ P 91005857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 23, value 1921826. -/
theorem cell4_meet : iter 23 10111762 = iter 23 91005857 := by
  decide +kernel
/-- Cell 5 at j = 548: u = 3 + 548*64 = 35075, B = 20203282, arrivals 156/156. -/
theorem cell5_arrivals :
    iter 156 20203282 = 1 ∧ iter 156 181829537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20203282 ↔ P 181829537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 54, value 692732. -/
theorem cell5_meet : iter 54 20203282 = iter 54 181829537 := by
  decide +kernel
/-- Cell 6 at j = 548: u = 99 + 548*128 = 70243, B = 40460050, arrivals 138/184. -/
theorem cell6_arrivals :
    iter 138 40460050 = 1 ∧ iter 184 364140449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40460050 ↔ P 364140449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 183, value 2. -/
theorem cell6_meet : iter 183 40460050 = iter 183 364140449 := by
  decide +kernel
/-- Cell 7 at j = 548: u = 35 + 548*256 = 140323, B = 80826130, arrivals 139/139. -/
theorem cell7_arrivals :
    iter 139 80826130 = 1 ∧ iter 139 727435169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80826130 ↔ P 727435169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 8091740. -/
theorem cell7_meet : iter 16 80826130 = iter 16 727435169 := by
  decide +kernel
/-- Cell 8 at j = 548: u = 419 + 548*512 = 280995, B = 161853202, arrivals 110/110. -/
theorem cell8_arrivals :
    iter 110 161853202 = 1 ∧ iter 110 1456678817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161853202 ↔ P 1456678817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 45, value 433073. -/
theorem cell8_meet : iter 45 161853202 = iter 45 1456678817 := by
  decide +kernel
/-- Cell 9 at j = 548: u = 675 + 548*1024 = 561827, B = 323612434, arrivals 111/111. -/
theorem cell9_arrivals :
    iter 111 323612434 = 1 ∧ iter 111 2912511905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323612434 ↔ P 2912511905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 49, value 54119. -/
theorem cell9_meet : iter 49 323612434 = iter 49 2912511905 := by
  decide +kernel
/-- Cell 10 at j = 548: u = 163 + 548*2048 = 1122467, B = 646541074, arrivals 80/80. -/
theorem cell10_arrivals :
    iter 80 646541074 = 1 ∧ iter 80 5818869665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 646541074 ↔ P 5818869665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 68, value 452. -/
theorem cell10_meet : iter 68 646541074 = iter 68 5818869665 := by
  decide +kernel
/-- Cell 11 at j = 548: u = 1187 + 548*4096 = 2245795, B = 1293578002, arrivals 162/162. -/
theorem cell11_arrivals :
    iter 162 1293578002 = 1 ∧ iter 162 11642202017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1293578002 ↔ P 11642202017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 20487917. -/
theorem cell11_meet : iter 25 1293578002 = iter 25 11642202017 := by
  decide +kernel
/-- Cell 12 at j = 548: u = 7331 + 548*8192 = 4496547, B = 2590011154, arrivals 117/114. -/
theorem cell12_arrivals :
    iter 117 2590011154 = 1 ∧ iter 114 23310100385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2590011154 ↔ P 23310100385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2590011154 ≠ iter k 23310100385 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 548: u = 3235 + 548*16384 = 8981667, B = 5173440274, arrivals 115/267. -/
theorem cell13_arrivals :
    iter 115 5173440274 = 1 ∧ iter 267 46560962465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5173440274 ↔ P 46560962465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 266, value 2. -/
theorem cell13_meet : iter 266 5173440274 = iter 266 46560962465 := by
  decide +kernel
/-- Cell 14 at j = 548: u = 11427 + 548*32768 = 17968291, B = 10349735698, arrivals 173/127. -/
theorem cell14_arrivals :
    iter 173 10349735698 = 1 ∧ iter 127 93147621281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10349735698 ↔ P 93147621281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 172, value 2. -/
theorem cell14_meet : iter 172 10349735698 = iter 172 93147621281 := by
  decide +kernel
/-- Cell 16 at j = 548: u = 27811 + 548*131072 = 71855267, B = 41388633874, arrivals 170/118. -/
theorem cell16_arrivals :
    iter 170 41388633874 = 1 ∧ iter 118 372497704865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41388633874 ↔ P 372497704865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 169, value 2. -/
theorem cell16_meet : iter 169 41388633874 = iter 169 372497704865 := by
  decide +kernel
/-- Cell 17 at j = 548: u = 224419 + 548*262144 = 143879331, B = 82874494738, arrivals 122/214. -/
theorem cell17_arrivals :
    iter 122 82874494738 = 1 ∧ iter 214 745870452641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82874494738 ↔ P 745870452641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 213, value 2. -/
theorem cell17_meet : iter 213 82874494738 = iter 213 745870452641 := by
  decide +kernel
/-- Cell 18 at j = 548: u = 93347 + 548*524288 = 287403171, B = 165544226578, arrivals 131/261. -/
theorem cell18_arrivals :
    iter 131 165544226578 = 1 ∧ iter 261 1489898039201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165544226578 ↔ P 1489898039201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 260, value 2. -/
theorem cell18_meet : iter 260 165544226578 = iter 260 1489898039201 := by
  decide +kernel
/-- Cell 28 at j = 548: u = 409824419 + 548*452984832 = 248645512355, B = 143219815116562, arrivals 266/266. -/
theorem cell28_arrivals :
    iter 266 143219815116562 = 1 ∧ iter 266 1288978336049057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143219815116562 ↔ P 1288978336049057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 200, value 47. -/
theorem cell28_meet : iter 200 143219815116562 = iter 200 1288978336049057 := by
  decide +kernel
/-- The 1 opposite-parity cells at j = 548: [12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2590011154 ≠ iter k 23310100385 :=
  cell12_never_meet k

end GuardedOutstandingJ548

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1081.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1081, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1081 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1081.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1081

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










/-- Cell 0 at j = 1081: u = 0 + 1081*2 = 2162, B = 1245394, arrivals 106/68. -/
theorem cell0_arrivals :
    iter 106 1245394 = 1 ∧ iter 68 11208545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1245394 ↔ P 11208545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 105, value 2. -/
theorem cell0_meet : iter 105 1245394 = iter 105 11208545 := by
  decide +kernel
/-- Cell 1 at j = 1081: u = 1 + 1081*4 = 4325, B = 2491282, arrivals 91/107. -/
theorem cell1_arrivals :
    iter 91 2491282 = 1 ∧ iter 107 22421537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2491282 ↔ P 22421537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 106, value 2. -/
theorem cell1_meet : iter 106 2491282 = iter 106 22421537 := by
  decide +kernel
/-- Cell 2 at j = 1081: u = 7 + 1081*8 = 8655, B = 4985362, arrivals 154/162. -/
theorem cell2_arrivals :
    iter 154 4985362 = 1 ∧ iter 162 44868257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4985362 ↔ P 44868257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 161, value 2. -/
theorem cell2_meet : iter 161 4985362 = iter 161 44868257 := by
  decide +kernel
/-- Cell 3 at j = 1081: u = 11 + 1081*16 = 17307, B = 9968914, arrivals 79/79. -/
theorem cell3_arrivals :
    iter 79 9968914 = 1 ∧ iter 79 89720225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9968914 ↔ P 89720225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 22, value 1263116. -/
theorem cell3_meet : iter 22 9968914 = iter 22 89720225 := by
  decide +kernel
/-- Cell 4 at j = 1081: u = 19 + 1081*32 = 34611, B = 19936018, arrivals 94/126. -/
theorem cell4_arrivals :
    iter 94 19936018 = 1 ∧ iter 126 179424161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19936018 ↔ P 179424161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 125, value 2. -/
theorem cell4_meet : iter 125 19936018 = iter 125 179424161 := by
  decide +kernel
/-- Cell 5 at j = 1081: u = 3 + 1081*64 = 69187, B = 39851794, arrivals 222/111. -/
theorem cell5_arrivals :
    iter 222 39851794 = 1 ∧ iter 111 358666145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39851794 ↔ P 358666145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 39851794 ≠ iter k 358666145 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1081: u = 99 + 1081*128 = 138467, B = 79757074, arrivals 185/185. -/
theorem cell6_arrivals :
    iter 185 79757074 = 1 ∧ iter 185 717813665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79757074 ↔ P 717813665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 8982803. -/
theorem cell6_meet : iter 19 79757074 = iter 19 717813665 := by
  decide +kernel
/-- Cell 7 at j = 1081: u = 35 + 1081*256 = 276771, B = 159420178, arrivals 205/205. -/
theorem cell7_arrivals :
    iter 205 159420178 = 1 ∧ iter 205 1434781601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159420178 ↔ P 1434781601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 23940029. -/
theorem cell7_meet : iter 17 159420178 = iter 17 1434781601 := by
  decide +kernel
/-- Cell 8 at j = 1081: u = 419 + 1081*512 = 553891, B = 319041298, arrivals 122/122. -/
theorem cell8_arrivals :
    iter 122 319041298 = 1 ∧ iter 122 2871371681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319041298 ↔ P 2871371681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 33, value 4796435. -/
theorem cell8_meet : iter 33 319041298 = iter 33 2871371681 := by
  decide +kernel
/-- Cell 9 at j = 1081: u = 675 + 1081*1024 = 1107619, B = 637988626, arrivals 115/115. -/
theorem cell9_arrivals :
    iter 115 637988626 = 1 ∧ iter 115 5741897633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 637988626 ↔ P 5741897633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 63, value 384527. -/
theorem cell9_meet : iter 63 637988626 = iter 63 5741897633 := by
  decide +kernel
/-- Cell 10 at j = 1081: u = 163 + 1081*2048 = 2214051, B = 1275293458, arrivals 78/189. -/
theorem cell10_arrivals :
    iter 78 1275293458 = 1 ∧ iter 189 11477641121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1275293458 ↔ P 11477641121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1275293458 ≠ iter k 11477641121 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1081: u = 1187 + 1081*4096 = 4428963, B = 2551082770, arrivals 79/133. -/
theorem cell11_arrivals :
    iter 79 2551082770 = 1 ∧ iter 133 22959744929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2551082770 ↔ P 22959744929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 132, value 2. -/
theorem cell11_meet : iter 132 2551082770 = iter 132 22959744929 := by
  decide +kernel
/-- Cell 12 at j = 1081: u = 7331 + 1081*8192 = 8862883, B = 5105020690, arrivals 134/134. -/
theorem cell12_arrivals :
    iter 134 5105020690 = 1 ∧ iter 134 45945186209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5105020690 ↔ P 45945186209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 74, value 40565. -/
theorem cell12_meet : iter 74 5105020690 = iter 74 45945186209 := by
  decide +kernel
/-- Cell 13 at j = 1081: u = 3235 + 1081*16384 = 17714339, B = 10203459346, arrivals 81/127. -/
theorem cell13_arrivals :
    iter 81 10203459346 = 1 ∧ iter 127 91831134113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10203459346 ↔ P 91831134113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 126, value 2. -/
theorem cell13_meet : iter 126 10203459346 = iter 126 91831134113 := by
  decide +kernel
/-- Cell 14 at j = 1081: u = 11427 + 1081*32768 = 35433635, B = 20409773842, arrivals 231/212. -/
theorem cell14_arrivals :
    iter 231 20409773842 = 1 ∧ iter 212 183687964577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20409773842 ↔ P 183687964577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 20409773842 ≠ iter k 183687964577 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1081: u = 27811 + 1081*131072 = 141716643, B = 81628786450, arrivals 206/206. -/
theorem cell16_arrivals :
    iter 206 81628786450 = 1 ∧ iter 206 734659078049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81628786450 ↔ P 734659078049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 90903593. -/
theorem cell16_meet : iter 32 81628786450 = iter 32 734659078049 := by
  decide +kernel
/-- Cell 17 at j = 1081: u = 224419 + 1081*262144 = 283602083, B = 163354799890, arrivals 123/139. -/
theorem cell17_arrivals :
    iter 123 163354799890 = 1 ∧ iter 139 1470193199009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163354799890 ↔ P 1470193199009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 138, value 2. -/
theorem cell17_meet : iter 138 163354799890 = iter 138 1470193199009 := by
  decide +kernel
/-- Cell 18 at j = 1081: u = 93347 + 1081*524288 = 566848675, B = 326504836882, arrivals 108/197. -/
theorem cell18_arrivals :
    iter 108 326504836882 = 1 ∧ iter 197 2938543531937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326504836882 ↔ P 2938543531937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 326504836882 ≠ iter k 2938543531937 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1081: u = 409824419 + 1081*452984832 = 490086427811, B = 282289782419218, arrivals 145/145. -/
theorem cell28_arrivals :
    iter 145 282289782419218 = 1 ∧ iter 145 2540608041772961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282289782419218 ↔ P 2540608041772961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 122, value 344. -/
theorem cell28_meet : iter 122 282289782419218 = iter 122 2540608041772961 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1081: [5, 10, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 39851794 ≠ iter k 358666145 ∧
    iter k 1275293458 ≠ iter k 11477641121 ∧
    iter k 20409773842 ≠ iter k 183687964577 ∧
    iter k 326504836882 ≠ iter k 2938543531937 :=
  ⟨cell5_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1081

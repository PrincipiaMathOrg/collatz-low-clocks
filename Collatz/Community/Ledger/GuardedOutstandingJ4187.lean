set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4187.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4187, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4187 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4187.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4187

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










/-- Cell 0 at j = 4187: u = 0 + 4187*2 = 8374, B = 4823506, arrivals 70/116. -/
theorem cell0_arrivals :
    iter 70 4823506 = 1 ∧ iter 116 43411553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4823506 ↔ P 43411553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 115, value 2. -/
theorem cell0_meet : iter 115 4823506 = iter 115 43411553 := by
  decide +kernel
/-- Cell 1 at j = 4187: u = 1 + 4187*4 = 16749, B = 9647506, arrivals 90/71. -/
theorem cell1_arrivals :
    iter 90 9647506 = 1 ∧ iter 71 86827553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9647506 ↔ P 86827553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9647506 ≠ iter k 86827553 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4187: u = 7 + 4187*8 = 33503, B = 19297810, arrivals 83/175. -/
theorem cell2_arrivals :
    iter 83 19297810 = 1 ∧ iter 175 173680289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19297810 ↔ P 173680289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 174, value 2. -/
theorem cell2_meet : iter 174 19297810 = iter 174 173680289 := by
  decide +kernel
/-- Cell 3 at j = 4187: u = 11 + 4187*16 = 67003, B = 38593810, arrivals 100/119. -/
theorem cell3_arrivals :
    iter 100 38593810 = 1 ∧ iter 119 347344289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38593810 ↔ P 347344289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38593810 ≠ iter k 347344289 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4187: u = 19 + 4187*32 = 134003, B = 77185810, arrivals 139/101. -/
theorem cell4_arrivals :
    iter 139 77185810 = 1 ∧ iter 101 694672289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77185810 ↔ P 694672289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 138, value 2. -/
theorem cell4_meet : iter 138 77185810 = iter 138 694672289 := by
  decide +kernel
/-- Cell 5 at j = 4187: u = 3 + 4187*64 = 267971, B = 154351378, arrivals 140/224. -/
theorem cell5_arrivals :
    iter 140 154351378 = 1 ∧ iter 224 1389162401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154351378 ↔ P 1389162401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 223, value 2. -/
theorem cell5_meet : iter 223 154351378 = iter 223 1389162401 := by
  decide +kernel
/-- Cell 6 at j = 4187: u = 99 + 4187*128 = 536035, B = 308756242, arrivals 103/103. -/
theorem cell6_arrivals :
    iter 103 308756242 = 1 ∧ iter 103 2778806177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308756242 ↔ P 2778806177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 74268938. -/
theorem cell6_meet : iter 29 308756242 = iter 29 2778806177 := by
  decide +kernel
/-- Cell 7 at j = 4187: u = 35 + 4187*256 = 1071907, B = 617418514, arrivals 329/161. -/
theorem cell7_arrivals :
    iter 329 617418514 = 1 ∧ iter 161 5556766625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617418514 ↔ P 5556766625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 328, value 2. -/
theorem cell7_meet : iter 328 617418514 = iter 328 5556766625 := by
  decide +kernel
/-- Cell 8 at j = 4187: u = 419 + 4187*512 = 2144163, B = 1235037970, arrivals 124/170. -/
theorem cell8_arrivals :
    iter 124 1235037970 = 1 ∧ iter 170 11115341729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1235037970 ↔ P 11115341729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 169, value 2. -/
theorem cell8_meet : iter 169 1235037970 = iter 169 11115341729 := by
  decide +kernel
/-- Cell 9 at j = 4187: u = 675 + 4187*1024 = 4288163, B = 2469981970, arrivals 106/144. -/
theorem cell9_arrivals :
    iter 106 2469981970 = 1 ∧ iter 144 22229837729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2469981970 ↔ P 22229837729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 143, value 2. -/
theorem cell9_meet : iter 143 2469981970 = iter 143 22229837729 := by
  decide +kernel
/-- Cell 10 at j = 4187: u = 163 + 4187*2048 = 8575139, B = 4939280146, arrivals 107/164. -/
theorem cell10_arrivals :
    iter 107 4939280146 = 1 ∧ iter 164 44453521313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4939280146 ↔ P 44453521313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4939280146 ≠ iter k 44453521313 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4187: u = 1187 + 4187*4096 = 17151139, B = 9879056146, arrivals 173/173. -/
theorem cell11_arrivals :
    iter 173 9879056146 = 1 ∧ iter 173 88911505313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9879056146 ↔ P 88911505313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 167085767. -/
theorem cell11_meet : iter 36 9879056146 = iter 36 88911505313 := by
  decide +kernel
/-- Cell 12 at j = 4187: u = 7331 + 4187*8192 = 34307235, B = 19760967442, arrivals 174/147. -/
theorem cell12_arrivals :
    iter 174 19760967442 = 1 ∧ iter 147 177848706977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19760967442 ↔ P 177848706977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19760967442 ≠ iter k 177848706977 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4187: u = 3235 + 4187*16384 = 68603043, B = 39515352850, arrivals 110/175. -/
theorem cell13_arrivals :
    iter 110 39515352850 = 1 ∧ iter 175 355638175649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39515352850 ↔ P 355638175649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39515352850 ≠ iter k 355638175649 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4187: u = 11427 + 4187*32768 = 137211043, B = 79033560850, arrivals 233/336. -/
theorem cell14_arrivals :
    iter 233 79033560850 = 1 ∧ iter 336 711302047649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79033560850 ↔ P 711302047649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 79033560850 ≠ iter k 711302047649 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4187: u = 27811 + 4187*131072 = 548826275, B = 316123934482, arrivals 151/151. -/
theorem cell16_arrivals :
    iter 151 316123934482 = 1 ∧ iter 151 2845115410337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316123934482 ↔ P 2845115410337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 625853315. -/
theorem cell16_meet : iter 28 316123934482 = iter 28 2845115410337 := by
  decide +kernel
/-- Cell 17 at j = 4187: u = 224419 + 4187*262144 = 1097821347, B = 632345095954, arrivals 190/179. -/
theorem cell17_arrivals :
    iter 190 632345095954 = 1 ∧ iter 179 5691105863585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 632345095954 ↔ P 5691105863585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 632345095954 ≠ iter k 5691105863585 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4187: u = 93347 + 4187*524288 = 2195287203, B = 1264485429010, arrivals 180/256. -/
theorem cell18_arrivals :
    iter 180 1264485429010 = 1 ∧ iter 256 11380368861089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1264485429010 ↔ P 11380368861089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 255, value 2. -/
theorem cell18_meet : iter 255 1264485429010 = iter 255 11380368861089 := by
  decide +kernel
/-- Cell 28 at j = 4187: u = 409824419 + 4187*452984832 = 1897057316003, B = 1092705014017810, arrivals 242/307. -/
theorem cell28_arrivals :
    iter 242 1092705014017810 = 1 ∧ iter 307 9834345126160289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1092705014017810 ↔ P 9834345126160289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1092705014017810 ≠ iter k 9834345126160289 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 4187: [1, 3, 10, 12, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9647506 ≠ iter k 86827553 ∧
    iter k 38593810 ≠ iter k 347344289 ∧
    iter k 4939280146 ≠ iter k 44453521313 ∧
    iter k 19760967442 ≠ iter k 177848706977 ∧
    iter k 39515352850 ≠ iter k 355638175649 ∧
    iter k 79033560850 ≠ iter k 711302047649 ∧
    iter k 632345095954 ≠ iter k 5691105863585 ∧
    iter k 1092705014017810 ≠ iter k 9834345126160289 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4187

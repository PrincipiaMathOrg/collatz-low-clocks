set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 538.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 538, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 538 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 538.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ538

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










/-- Cell 0 at j = 538: u = 0 + 538*2 = 1076, B = 619858, arrivals 94/140. -/
theorem cell0_arrivals :
    iter 94 619858 = 1 ∧ iter 140 5578721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619858 ↔ P 5578721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 139, value 2. -/
theorem cell0_meet : iter 139 619858 = iter 139 5578721 := by
  decide +kernel
/-- Cell 1 at j = 538: u = 1 + 538*4 = 2153, B = 1240210, arrivals 76/114. -/
theorem cell1_arrivals :
    iter 76 1240210 = 1 ∧ iter 114 11161889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1240210 ↔ P 11161889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 113, value 2. -/
theorem cell1_meet : iter 113 1240210 = iter 113 11161889 := by
  decide +kernel
/-- Cell 2 at j = 538: u = 7 + 538*8 = 4311, B = 2483218, arrivals 61/210. -/
theorem cell2_arrivals :
    iter 61 2483218 = 1 ∧ iter 210 22348961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2483218 ↔ P 22348961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2483218 ≠ iter k 22348961 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 538: u = 11 + 538*16 = 8619, B = 4964626, arrivals 97/162. -/
theorem cell3_arrivals :
    iter 97 4964626 = 1 ∧ iter 162 44681633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4964626 ↔ P 44681633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4964626 ≠ iter k 44681633 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 538: u = 19 + 538*32 = 17235, B = 9927442, arrivals 98/155. -/
theorem cell4_arrivals :
    iter 98 9927442 = 1 ∧ iter 155 89346977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9927442 ↔ P 89346977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 9927442 ≠ iter k 89346977 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 538: u = 3 + 538*64 = 34435, B = 19834642, arrivals 99/129. -/
theorem cell5_arrivals :
    iter 99 19834642 = 1 ∧ iter 129 178511777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19834642 ↔ P 178511777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 128, value 2. -/
theorem cell5_meet : iter 128 19834642 = iter 128 178511777 := by
  decide +kernel
/-- Cell 6 at j = 538: u = 99 + 538*128 = 68963, B = 39722770, arrivals 165/165. -/
theorem cell6_arrivals :
    iter 165 39722770 = 1 ∧ iter 165 357504929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39722770 ↔ P 357504929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 3185003. -/
theorem cell6_meet : iter 29 39722770 = iter 29 357504929 := by
  decide +kernel
/-- Cell 7 at j = 538: u = 35 + 538*256 = 137763, B = 79351570, arrivals 101/177. -/
theorem cell7_arrivals :
    iter 101 79351570 = 1 ∧ iter 177 714164129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79351570 ↔ P 714164129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 176, value 2. -/
theorem cell7_meet : iter 176 79351570 = iter 176 714164129 := by
  decide +kernel
/-- Cell 8 at j = 538: u = 419 + 538*512 = 275875, B = 158904082, arrivals 105/105. -/
theorem cell8_arrivals :
    iter 105 158904082 = 1 ∧ iter 105 1430136737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158904082 ↔ P 1430136737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 44, value 68879369. -/
theorem cell8_meet : iter 44 158904082 = iter 44 1430136737 := by
  decide +kernel
/-- Cell 9 at j = 538: u = 675 + 538*1024 = 551587, B = 317714194, arrivals 130/114. -/
theorem cell9_arrivals :
    iter 130 317714194 = 1 ∧ iter 114 2859427745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317714194 ↔ P 2859427745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 129, value 2. -/
theorem cell9_meet : iter 129 317714194 = iter 129 2859427745 := by
  decide +kernel
/-- Cell 10 at j = 538: u = 163 + 538*2048 = 1101987, B = 634744594, arrivals 142/104. -/
theorem cell10_arrivals :
    iter 142 634744594 = 1 ∧ iter 104 5712701345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 634744594 ↔ P 5712701345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 141, value 2. -/
theorem cell10_meet : iter 141 634744594 = iter 141 5712701345 := by
  decide +kernel
/-- Cell 11 at j = 538: u = 1187 + 538*4096 = 2204835, B = 1269985042, arrivals 181/208. -/
theorem cell11_arrivals :
    iter 181 1269985042 = 1 ∧ iter 208 11429865377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1269985042 ↔ P 11429865377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1269985042 ≠ iter k 11429865377 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 538: u = 7331 + 538*8192 = 4414627, B = 2542825234, arrivals 125/133. -/
theorem cell12_arrivals :
    iter 125 2542825234 = 1 ∧ iter 133 22885427105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2542825234 ↔ P 22885427105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 132, value 2. -/
theorem cell12_meet : iter 132 2542825234 = iter 132 22885427105 := by
  decide +kernel
/-- Cell 13 at j = 538: u = 3235 + 538*16384 = 8817827, B = 5079068434, arrivals 145/183. -/
theorem cell13_arrivals :
    iter 145 5079068434 = 1 ∧ iter 183 45711615905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5079068434 ↔ P 45711615905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 182, value 2. -/
theorem cell13_meet : iter 182 5079068434 = iter 182 45711615905 := by
  decide +kernel
/-- Cell 14 at j = 538: u = 11427 + 538*32768 = 17640611, B = 10160992018, arrivals 165/138. -/
theorem cell14_arrivals :
    iter 165 10160992018 = 1 ∧ iter 138 91448928161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10160992018 ↔ P 91448928161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 10160992018 ≠ iter k 91448928161 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 538: u = 27811 + 538*131072 = 70544547, B = 40633659154, arrivals 186/167. -/
theorem cell16_arrivals :
    iter 186 40633659154 = 1 ∧ iter 167 365702932385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40633659154 ↔ P 365702932385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 40633659154 ≠ iter k 365702932385 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 538: u = 224419 + 538*262144 = 141257891, B = 81364545298, arrivals 279/279. -/
theorem cell17_arrivals :
    iter 279 81364545298 = 1 ∧ iter 279 732280907681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81364545298 ↔ P 732280907681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 51, value 3401687. -/
theorem cell17_meet : iter 51 81364545298 = iter 51 732280907681 := by
  decide +kernel
/-- Cell 18 at j = 538: u = 93347 + 538*524288 = 282160291, B = 162524327698, arrivals 169/169. -/
theorem cell18_arrivals :
    iter 169 162524327698 = 1 ∧ iter 169 1462718949281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162524327698 ↔ P 1462718949281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 59, value 2149922. -/
theorem cell18_meet : iter 59 162524327698 = iter 59 1462718949281 := by
  decide +kernel
/-- Cell 28 at j = 538: u = 409824419 + 538*452984832 = 244115664035, B = 140610622484242, arrivals 280/231. -/
theorem cell28_arrivals :
    iter 280 140610622484242 = 1 ∧ iter 231 1265495602358177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140610622484242 ↔ P 1265495602358177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 140610622484242 ≠ iter k 1265495602358177 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 538: [2, 3, 4, 11, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2483218 ≠ iter k 22348961 ∧
    iter k 4964626 ≠ iter k 44681633 ∧
    iter k 9927442 ≠ iter k 89346977 ∧
    iter k 1269985042 ≠ iter k 11429865377 ∧
    iter k 10160992018 ≠ iter k 91448928161 ∧
    iter k 40633659154 ≠ iter k 365702932385 ∧
    iter k 140610622484242 ≠ iter k 1265495602358177 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ538

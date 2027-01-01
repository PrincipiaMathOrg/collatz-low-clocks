set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3946.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3946, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3946 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3946.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3946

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










/-- Cell 0 at j = 3946: u = 0 + 3946*2 = 7892, B = 4545874, arrivals 81/92. -/
theorem cell0_arrivals :
    iter 81 4545874 = 1 ∧ iter 92 40912865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4545874 ↔ P 40912865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4545874 ≠ iter k 40912865 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3946: u = 1 + 3946*4 = 15785, B = 9092242, arrivals 185/166. -/
theorem cell1_arrivals :
    iter 185 9092242 = 1 ∧ iter 166 81830177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9092242 ↔ P 81830177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9092242 ≠ iter k 81830177 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3946: u = 7 + 3946*8 = 31575, B = 18187282, arrivals 59/232. -/
theorem cell2_arrivals :
    iter 59 18187282 = 1 ∧ iter 232 163685537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18187282 ↔ P 163685537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18187282 ≠ iter k 163685537 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3946: u = 11 + 3946*16 = 63147, B = 36372754, arrivals 168/95. -/
theorem cell3_arrivals :
    iter 168 36372754 = 1 ∧ iter 95 327354785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36372754 ↔ P 327354785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36372754 ≠ iter k 327354785 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3946: u = 19 + 3946*32 = 126291, B = 72743698, arrivals 142/96. -/
theorem cell4_arrivals :
    iter 142 72743698 = 1 ∧ iter 96 654693281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72743698 ↔ P 654693281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 141, value 2. -/
theorem cell4_meet : iter 141 72743698 = iter 141 654693281 := by
  decide +kernel
/-- Cell 5 at j = 3946: u = 3 + 3946*64 = 252547, B = 145467154, arrivals 94/170. -/
theorem cell5_arrivals :
    iter 94 145467154 = 1 ∧ iter 170 1309204385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145467154 ↔ P 1309204385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 145467154 = iter 169 1309204385 := by
  decide +kernel
/-- Cell 6 at j = 3946: u = 99 + 3946*128 = 505187, B = 290987794, arrivals 144/95. -/
theorem cell6_arrivals :
    iter 144 290987794 = 1 ∧ iter 95 2618890145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290987794 ↔ P 2618890145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 290987794 ≠ iter k 2618890145 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3946: u = 35 + 3946*256 = 1010211, B = 581881618, arrivals 153/99. -/
theorem cell7_arrivals :
    iter 153 581881618 = 1 ∧ iter 99 5236934561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581881618 ↔ P 5236934561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 152, value 2. -/
theorem cell7_meet : iter 152 581881618 = iter 152 5236934561 := by
  decide +kernel
/-- Cell 8 at j = 3946: u = 419 + 3946*512 = 2020771, B = 1163964178, arrivals 211/211. -/
theorem cell8_arrivals :
    iter 211 1163964178 = 1 ∧ iter 211 10475677601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1163964178 ↔ P 10475677601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 294961115. -/
theorem cell8_meet : iter 21 1163964178 = iter 21 10475677601 := by
  decide +kernel
/-- Cell 9 at j = 3946: u = 675 + 3946*1024 = 4041379, B = 2327834386, arrivals 147/182. -/
theorem cell9_arrivals :
    iter 147 2327834386 = 1 ∧ iter 182 20950509473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2327834386 ↔ P 20950509473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2327834386 ≠ iter k 20950509473 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3946: u = 163 + 3946*2048 = 8081571, B = 4654984978, arrivals 156/259. -/
theorem cell10_arrivals :
    iter 156 4654984978 = 1 ∧ iter 259 41894864801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4654984978 ↔ P 41894864801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4654984978 ≠ iter k 41894864801 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3946: u = 1187 + 3946*4096 = 16164003, B = 9310465810, arrivals 103/152. -/
theorem cell11_arrivals :
    iter 103 9310465810 = 1 ∧ iter 152 83794192289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9310465810 ↔ P 83794192289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9310465810 ≠ iter k 83794192289 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3946: u = 7331 + 3946*8192 = 32332963, B = 18623786770, arrivals 93/131. -/
theorem cell12_arrivals :
    iter 93 18623786770 = 1 ∧ iter 131 167614080929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18623786770 ↔ P 167614080929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 130, value 2. -/
theorem cell12_meet : iter 130 18623786770 = iter 130 167614080929 := by
  decide +kernel
/-- Cell 13 at j = 3946: u = 3235 + 3946*16384 = 64654499, B = 37240991506, arrivals 102/154. -/
theorem cell13_arrivals :
    iter 102 37240991506 = 1 ∧ iter 154 335168923553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37240991506 ↔ P 335168923553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 37240991506 = iter 153 335168923553 := by
  decide +kernel
/-- Cell 14 at j = 3946: u = 11427 + 3946*32768 = 129313955, B = 74484838162, arrivals 198/225. -/
theorem cell14_arrivals :
    iter 198 74484838162 = 1 ∧ iter 225 670363543457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74484838162 ↔ P 670363543457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 74484838162 ≠ iter k 670363543457 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3946: u = 27811 + 3946*131072 = 517237923, B = 297929043730, arrivals 246/200. -/
theorem cell16_arrivals :
    iter 246 297929043730 = 1 ∧ iter 200 2681361393569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297929043730 ↔ P 2681361393569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 245, value 2. -/
theorem cell16_meet : iter 245 297929043730 = iter 245 2681361393569 := by
  decide +kernel
/-- Cell 17 at j = 3946: u = 224419 + 3946*262144 = 1034644643, B = 595955314450, arrivals 98/182. -/
theorem cell17_arrivals :
    iter 98 595955314450 = 1 ∧ iter 182 5363597830049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595955314450 ↔ P 5363597830049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 181, value 2. -/
theorem cell17_meet : iter 181 595955314450 = iter 181 5363597830049 := by
  decide +kernel
/-- Cell 18 at j = 3946: u = 93347 + 3946*524288 = 2068933795, B = 1191705866002, arrivals 202/159. -/
theorem cell18_arrivals :
    iter 202 1191705866002 = 1 ∧ iter 159 10725352794017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1191705866002 ↔ P 10725352794017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1191705866002 ≠ iter k 10725352794017 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3946: u = 409824419 + 3946*452984832 = 1787887971491, B = 1029823471578898, arrivals 164/237. -/
theorem cell28_arrivals :
    iter 164 1029823471578898 = 1 ∧ iter 237 9268411244210081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1029823471578898 ↔ P 9268411244210081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1029823471578898 ≠ iter k 9268411244210081 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 3946: [0, 1, 2, 3, 6, 9, 10, 11, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4545874 ≠ iter k 40912865 ∧
    iter k 9092242 ≠ iter k 81830177 ∧
    iter k 18187282 ≠ iter k 163685537 ∧
    iter k 36372754 ≠ iter k 327354785 ∧
    iter k 290987794 ≠ iter k 2618890145 ∧
    iter k 2327834386 ≠ iter k 20950509473 ∧
    iter k 4654984978 ≠ iter k 41894864801 ∧
    iter k 9310465810 ≠ iter k 83794192289 ∧
    iter k 74484838162 ≠ iter k 670363543457 ∧
    iter k 1191705866002 ≠ iter k 10725352794017 ∧
    iter k 1029823471578898 ≠ iter k 9268411244210081 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3946

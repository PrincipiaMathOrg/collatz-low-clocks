set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3823.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3823, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3823 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3823.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3823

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










/-- Cell 0 at j = 3823: u = 0 + 3823*2 = 7646, B = 4404178, arrivals 100/100. -/
theorem cell0_arrivals :
    iter 100 4404178 = 1 ∧ iter 100 39637601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4404178 ↔ P 39637601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 61, value 1181. -/
theorem cell0_meet : iter 61 4404178 = iter 61 39637601 := by
  decide +kernel
/-- Cell 1 at j = 3823: u = 1 + 3823*4 = 15293, B = 8808850, arrivals 112/128. -/
theorem cell1_arrivals :
    iter 112 8808850 = 1 ∧ iter 128 79279649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8808850 ↔ P 79279649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 127, value 2. -/
theorem cell1_meet : iter 127 8808850 = iter 127 79279649 := by
  decide +kernel
/-- Cell 2 at j = 3823: u = 7 + 3823*8 = 30591, B = 17620498, arrivals 102/113. -/
theorem cell2_arrivals :
    iter 102 17620498 = 1 ∧ iter 113 158584481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17620498 ↔ P 158584481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17620498 ≠ iter k 158584481 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3823: u = 11 + 3823*16 = 61179, B = 35239186, arrivals 149/141. -/
theorem cell3_arrivals :
    iter 149 35239186 = 1 ∧ iter 141 317152673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35239186 ↔ P 317152673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 35239186 = iter 148 317152673 := by
  decide +kernel
/-- Cell 4 at j = 3823: u = 19 + 3823*32 = 122355, B = 70476562, arrivals 134/150. -/
theorem cell4_arrivals :
    iter 134 70476562 = 1 ∧ iter 150 634289057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70476562 ↔ P 634289057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 149, value 2. -/
theorem cell4_meet : iter 149 70476562 = iter 149 634289057 := by
  decide +kernel
/-- Cell 5 at j = 3823: u = 3 + 3823*64 = 244675, B = 140932882, arrivals 162/135. -/
theorem cell5_arrivals :
    iter 162 140932882 = 1 ∧ iter 135 1268395937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140932882 ↔ P 1268395937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 140932882 ≠ iter k 1268395937 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3823: u = 99 + 3823*128 = 489443, B = 281919250, arrivals 120/120. -/
theorem cell6_arrivals :
    iter 120 281919250 = 1 ∧ iter 120 2537273249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281919250 ↔ P 2537273249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 93, value 183926. -/
theorem cell6_meet : iter 93 281919250 = iter 93 2537273249 := by
  decide +kernel
/-- Cell 7 at j = 3823: u = 35 + 3823*256 = 978723, B = 563744530, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 563744530 = 1 ∧ iter 107 5073700769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563744530 ↔ P 5073700769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 126985745. -/
theorem cell7_meet : iter 18 563744530 = iter 18 5073700769 := by
  decide +kernel
/-- Cell 8 at j = 3823: u = 419 + 3823*512 = 1957795, B = 1127690002, arrivals 165/154. -/
theorem cell8_arrivals :
    iter 165 1127690002 = 1 ∧ iter 154 10149210017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1127690002 ↔ P 10149210017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1127690002 ≠ iter k 10149210017 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3823: u = 675 + 3823*1024 = 3915427, B = 2255286034, arrivals 155/139. -/
theorem cell9_arrivals :
    iter 155 2255286034 = 1 ∧ iter 139 20297574305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2255286034 ↔ P 20297574305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 154, value 2. -/
theorem cell9_meet : iter 154 2255286034 = iter 154 20297574305 := by
  decide +kernel
/-- Cell 10 at j = 3823: u = 163 + 3823*2048 = 7829667, B = 4509888274, arrivals 110/213. -/
theorem cell10_arrivals :
    iter 110 4509888274 = 1 ∧ iter 213 40588994465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4509888274 ↔ P 40588994465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4509888274 ≠ iter k 40588994465 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3823: u = 1187 + 3823*4096 = 15660195, B = 9020272402, arrivals 195/195. -/
theorem cell11_arrivals :
    iter 195 9020272402 = 1 ∧ iter 195 81182451617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9020272402 ↔ P 81182451617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 73, value 430049. -/
theorem cell11_meet : iter 73 9020272402 = iter 73 81182451617 := by
  decide +kernel
/-- Cell 12 at j = 3823: u = 7331 + 3823*8192 = 31325347, B = 18043399954, arrivals 123/234. -/
theorem cell12_arrivals :
    iter 123 18043399954 = 1 ∧ iter 234 162390599585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18043399954 ↔ P 162390599585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18043399954 ≠ iter k 162390599585 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3823: u = 3235 + 3823*16384 = 62639267, B = 36080217874, arrivals 216/162. -/
theorem cell13_arrivals :
    iter 216 36080217874 = 1 ∧ iter 162 324721960865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36080217874 ↔ P 324721960865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 215, value 2. -/
theorem cell13_meet : iter 215 36080217874 = iter 215 324721960865 := by
  decide +kernel
/-- Cell 14 at j = 3823: u = 11427 + 3823*32768 = 125283491, B = 72163290898, arrivals 141/217. -/
theorem cell14_arrivals :
    iter 141 72163290898 = 1 ∧ iter 217 649469618081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72163290898 ↔ P 649469618081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 216, value 2. -/
theorem cell14_meet : iter 216 72163290898 = iter 216 649469618081 := by
  decide +kernel
/-- Cell 16 at j = 3823: u = 27811 + 3823*131072 = 501116067, B = 288642854674, arrivals 165/238. -/
theorem cell16_arrivals :
    iter 165 288642854674 = 1 ∧ iter 238 2597785692065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288642854674 ↔ P 2597785692065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 288642854674 ≠ iter k 2597785692065 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3823: u = 224419 + 3823*262144 = 1002400931, B = 577382936338, arrivals 144/201. -/
theorem cell17_arrivals :
    iter 144 577382936338 = 1 ∧ iter 201 5196446427041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577382936338 ↔ P 5196446427041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 577382936338 ≠ iter k 5196446427041 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3823: u = 93347 + 3823*524288 = 2004446371, B = 1154561109778, arrivals 175/175. -/
theorem cell18_arrivals :
    iter 175 1154561109778 = 1 ∧ iter 175 10391049988001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1154561109778 ↔ P 10391049988001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 53, value 325821530. -/
theorem cell18_meet : iter 53 1154561109778 = iter 53 10391049988001 := by
  decide +kernel
/-- Cell 28 at j = 3823: u = 409824419 + 3823*452984832 = 1732170837155, B = 997730402201362, arrivals 172/234. -/
theorem cell28_arrivals :
    iter 172 997730402201362 = 1 ∧ iter 234 8979573619812257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 997730402201362 ↔ P 8979573619812257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 233, value 2. -/
theorem cell28_meet : iter 233 997730402201362 = iter 233 8979573619812257 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3823: [2, 5, 8, 10, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17620498 ≠ iter k 158584481 ∧
    iter k 140932882 ≠ iter k 1268395937 ∧
    iter k 1127690002 ≠ iter k 10149210017 ∧
    iter k 4509888274 ≠ iter k 40588994465 ∧
    iter k 18043399954 ≠ iter k 162390599585 ∧
    iter k 288642854674 ≠ iter k 2597785692065 ∧
    iter k 577382936338 ≠ iter k 5196446427041 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3823

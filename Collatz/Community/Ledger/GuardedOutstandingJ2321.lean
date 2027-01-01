set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2321.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2321, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2321 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2321.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2321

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










/-- Cell 0 at j = 2321: u = 0 + 2321*2 = 4642, B = 2673874, arrivals 96/80. -/
theorem cell0_arrivals :
    iter 96 2673874 = 1 ∧ iter 80 24064865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2673874 ↔ P 24064865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 95, value 2. -/
theorem cell0_meet : iter 95 2673874 = iter 95 24064865 := by
  decide +kernel
/-- Cell 1 at j = 2321: u = 1 + 2321*4 = 9285, B = 5348242, arrivals 113/113. -/
theorem cell1_arrivals :
    iter 113 5348242 = 1 ∧ iter 113 48134177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5348242 ↔ P 48134177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 58, value 3827. -/
theorem cell1_meet : iter 58 5348242 = iter 58 48134177 := by
  decide +kernel
/-- Cell 2 at j = 2321: u = 7 + 2321*8 = 18575, B = 10699282, arrivals 125/106. -/
theorem cell2_arrivals :
    iter 125 10699282 = 1 ∧ iter 106 96293537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10699282 ↔ P 96293537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10699282 ≠ iter k 96293537 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2321: u = 11 + 2321*16 = 37147, B = 21396754, arrivals 107/107. -/
theorem cell3_arrivals :
    iter 107 21396754 = 1 ∧ iter 107 192570785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21396754 ↔ P 192570785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 43, value 229007. -/
theorem cell3_meet : iter 43 21396754 = iter 43 192570785 := by
  decide +kernel
/-- Cell 4 at j = 2321: u = 19 + 2321*32 = 74291, B = 42791698, arrivals 127/127. -/
theorem cell4_arrivals :
    iter 127 42791698 = 1 ∧ iter 127 385125281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42791698 ↔ P 385125281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 21, value 3614627. -/
theorem cell4_meet : iter 21 42791698 = iter 21 385125281 := by
  decide +kernel
/-- Cell 5 at j = 2321: u = 3 + 2321*64 = 148547, B = 85563154, arrivals 128/85. -/
theorem cell5_arrivals :
    iter 128 85563154 = 1 ∧ iter 85 770068385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85563154 ↔ P 770068385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 85563154 ≠ iter k 770068385 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2321: u = 99 + 2321*128 = 297187, B = 171179794, arrivals 194/194. -/
theorem cell6_arrivals :
    iter 194 171179794 = 1 ∧ iter 194 1540618145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171179794 ↔ P 1540618145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 74, value 330527. -/
theorem cell6_meet : iter 74 171179794 = iter 74 1540618145 := by
  decide +kernel
/-- Cell 7 at j = 2321: u = 35 + 2321*256 = 594211, B = 342265618, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 342265618 = 1 ∧ iter 122 3080390561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342265618 ↔ P 3080390561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 51397814. -/
theorem cell7_meet : iter 17 342265618 = iter 17 3080390561 := by
  decide +kernel
/-- Cell 8 at j = 2321: u = 419 + 2321*512 = 1188771, B = 684732178, arrivals 120/120. -/
theorem cell8_arrivals :
    iter 120 684732178 = 1 ∧ iter 120 6162589601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 684732178 ↔ P 6162589601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 38, value 965081. -/
theorem cell8_meet : iter 38 684732178 = iter 38 6162589601 := by
  decide +kernel
/-- Cell 9 at j = 2321: u = 675 + 2321*1024 = 2377379, B = 1369370386, arrivals 105/113. -/
theorem cell9_arrivals :
    iter 105 1369370386 = 1 ∧ iter 113 12324333473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1369370386 ↔ P 12324333473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 112, value 2. -/
theorem cell9_meet : iter 112 1369370386 = iter 112 12324333473 := by
  decide +kernel
/-- Cell 10 at j = 2321: u = 163 + 2321*2048 = 4753571, B = 2738056978, arrivals 90/179. -/
theorem cell10_arrivals :
    iter 90 2738056978 = 1 ∧ iter 179 24642512801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2738056978 ↔ P 24642512801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2738056978 ≠ iter k 24642512801 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2321: u = 1187 + 2321*4096 = 9508003, B = 5476609810, arrivals 180/218. -/
theorem cell11_arrivals :
    iter 180 5476609810 = 1 ∧ iter 218 49289488289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5476609810 ↔ P 49289488289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 217, value 2. -/
theorem cell11_meet : iter 217 5476609810 = iter 217 49289488289 := by
  decide +kernel
/-- Cell 12 at j = 2321: u = 7331 + 2321*8192 = 19020963, B = 10956074770, arrivals 116/173. -/
theorem cell12_arrivals :
    iter 116 10956074770 = 1 ∧ iter 173 98604672929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10956074770 ↔ P 98604672929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10956074770 ≠ iter k 98604672929 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2321: u = 3235 + 2321*16384 = 38030499, B = 21905567506, arrivals 128/258. -/
theorem cell13_arrivals :
    iter 128 21905567506 = 1 ∧ iter 258 197150107553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21905567506 ↔ P 197150107553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 257, value 2. -/
theorem cell13_meet : iter 257 21905567506 = iter 257 197150107553 := by
  decide +kernel
/-- Cell 14 at j = 2321: u = 11427 + 2321*32768 = 76065955, B = 43813990162, arrivals 164/194. -/
theorem cell14_arrivals :
    iter 164 43813990162 = 1 ∧ iter 194 394325911457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43813990162 ↔ P 394325911457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 193, value 2. -/
theorem cell14_meet : iter 193 43813990162 = iter 193 394325911457 := by
  decide +kernel
/-- Cell 16 at j = 2321: u = 27811 + 2321*131072 = 304245923, B = 175245651730, arrivals 128/128. -/
theorem cell16_arrivals :
    iter 128 175245651730 = 1 ∧ iter 128 1577210865569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175245651730 ↔ P 1577210865569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 246996047. -/
theorem cell16_meet : iter 38 175245651730 = iter 38 1577210865569 := by
  decide +kernel
/-- Cell 17 at j = 2321: u = 224419 + 2321*262144 = 608660643, B = 350588530450, arrivals 129/129. -/
theorem cell17_arrivals :
    iter 129 350588530450 = 1 ∧ iter 129 3155296774049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350588530450 ↔ P 3155296774049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 63, value 7826105. -/
theorem cell17_meet : iter 63 350588530450 = iter 63 3155296774049 := by
  decide +kernel
/-- Cell 18 at j = 2321: u = 93347 + 2321*524288 = 1216965795, B = 700972298002, arrivals 98/271. -/
theorem cell18_arrivals :
    iter 98 700972298002 = 1 ∧ iter 271 6308750682017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 700972298002 ↔ P 6308750682017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 700972298002 ≠ iter k 6308750682017 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2321: u = 409824419 + 2321*452984832 = 1051787619491, B = 605829668826898, arrivals 257/184. -/
theorem cell28_arrivals :
    iter 257 605829668826898 = 1 ∧ iter 184 5452467019442081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605829668826898 ↔ P 5452467019442081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 605829668826898 ≠ iter k 5452467019442081 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2321: [2, 5, 10, 12, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10699282 ≠ iter k 96293537 ∧
    iter k 85563154 ≠ iter k 770068385 ∧
    iter k 2738056978 ≠ iter k 24642512801 ∧
    iter k 10956074770 ≠ iter k 98604672929 ∧
    iter k 700972298002 ≠ iter k 6308750682017 ∧
    iter k 605829668826898 ≠ iter k 5452467019442081 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2321

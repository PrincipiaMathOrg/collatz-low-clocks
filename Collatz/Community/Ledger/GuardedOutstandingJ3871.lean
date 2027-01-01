set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3871.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3871, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3871 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3871.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3871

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










/-- Cell 0 at j = 3871: u = 0 + 3871*2 = 7742, B = 4459474, arrivals 108/119. -/
theorem cell0_arrivals :
    iter 108 4459474 = 1 ∧ iter 119 40135265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4459474 ↔ P 40135265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4459474 ≠ iter k 40135265 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3871: u = 1 + 3871*4 = 15485, B = 8919442, arrivals 139/109. -/
theorem cell1_arrivals :
    iter 139 8919442 = 1 ∧ iter 109 80274977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8919442 ↔ P 80274977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 8919442 = iter 138 80274977 := by
  decide +kernel
/-- Cell 2 at j = 3871: u = 7 + 3871*8 = 30975, B = 17841682, arrivals 129/113. -/
theorem cell2_arrivals :
    iter 129 17841682 = 1 ∧ iter 113 160575137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17841682 ↔ P 160575137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 128, value 2. -/
theorem cell2_meet : iter 128 17841682 = iter 128 160575137 := by
  decide +kernel
/-- Cell 3 at j = 3871: u = 11 + 3871*16 = 61947, B = 35681554, arrivals 141/141. -/
theorem cell3_arrivals :
    iter 141 35681554 = 1 ∧ iter 141 321133985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35681554 ↔ P 321133985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 81, value 182. -/
theorem cell3_meet : iter 81 35681554 = iter 81 321133985 := by
  decide +kernel
/-- Cell 4 at j = 3871: u = 19 + 3871*32 = 123891, B = 71361298, arrivals 112/123. -/
theorem cell4_arrivals :
    iter 112 71361298 = 1 ∧ iter 123 642251681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71361298 ↔ P 642251681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71361298 ≠ iter k 642251681 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3871: u = 3 + 3871*64 = 247747, B = 142702354, arrivals 189/132. -/
theorem cell5_arrivals :
    iter 189 142702354 = 1 ∧ iter 132 1284321185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142702354 ↔ P 1284321185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 142702354 ≠ iter k 1284321185 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3871: u = 99 + 3871*128 = 495587, B = 285458194, arrivals 144/68. -/
theorem cell6_arrivals :
    iter 144 285458194 = 1 ∧ iter 68 2569123745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285458194 ↔ P 2569123745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 143, value 2. -/
theorem cell6_meet : iter 143 285458194 = iter 143 2569123745 := by
  decide +kernel
/-- Cell 7 at j = 3871: u = 35 + 3871*256 = 991011, B = 570822418, arrivals 191/191. -/
theorem cell7_arrivals :
    iter 191 570822418 = 1 ∧ iter 191 5137401761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570822418 ↔ P 5137401761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 128580068. -/
theorem cell7_meet : iter 18 570822418 = iter 18 5137401761 := by
  decide +kernel
/-- Cell 8 at j = 3871: u = 419 + 3871*512 = 1982371, B = 1141845778, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 1141845778 = 1 ∧ iter 119 10276612001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1141845778 ↔ P 10276612001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 18084755. -/
theorem cell8_meet : iter 25 1141845778 = iter 25 10276612001 := by
  decide +kernel
/-- Cell 9 at j = 3871: u = 675 + 3871*1024 = 3964579, B = 2283597586, arrivals 120/193. -/
theorem cell9_arrivals :
    iter 120 2283597586 = 1 ∧ iter 193 20552378273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2283597586 ↔ P 20552378273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2283597586 ≠ iter k 20552378273 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3871: u = 163 + 3871*2048 = 7927971, B = 4566511378, arrivals 194/194. -/
theorem cell10_arrivals :
    iter 194 4566511378 = 1 ∧ iter 194 41098602401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4566511378 ↔ P 41098602401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 117, value 389. -/
theorem cell10_meet : iter 117 4566511378 = iter 117 41098602401 := by
  decide +kernel
/-- Cell 11 at j = 3871: u = 1187 + 3871*4096 = 15856803, B = 9133518610, arrivals 149/195. -/
theorem cell11_arrivals :
    iter 149 9133518610 = 1 ∧ iter 195 82201667489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9133518610 ↔ P 82201667489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 194, value 2. -/
theorem cell11_meet : iter 194 9133518610 = iter 194 82201667489 := by
  decide +kernel
/-- Cell 12 at j = 3871: u = 7331 + 3871*8192 = 31718563, B = 18269892370, arrivals 139/234. -/
theorem cell12_arrivals :
    iter 139 18269892370 = 1 ∧ iter 234 164429031329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18269892370 ↔ P 164429031329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18269892370 ≠ iter k 164429031329 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3871: u = 3235 + 3871*16384 = 63425699, B = 36533202706, arrivals 140/197. -/
theorem cell13_arrivals :
    iter 140 36533202706 = 1 ∧ iter 197 328798824353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36533202706 ↔ P 328798824353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36533202706 ≠ iter k 328798824353 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3871: u = 11427 + 3871*32768 = 126856355, B = 73069260562, arrivals 160/179. -/
theorem cell14_arrivals :
    iter 160 73069260562 = 1 ∧ iter 179 657623345057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73069260562 ↔ P 657623345057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 73069260562 ≠ iter k 657623345057 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3871: u = 27811 + 3871*131072 = 507407523, B = 292266733330, arrivals 97/181. -/
theorem cell16_arrivals :
    iter 97 292266733330 = 1 ∧ iter 181 2630400599969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292266733330 ↔ P 2630400599969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 180, value 2. -/
theorem cell16_meet : iter 180 292266733330 = iter 180 2630400599969 := by
  decide +kernel
/-- Cell 17 at j = 3871: u = 224419 + 3871*262144 = 1014983843, B = 584630693650, arrivals 193/201. -/
theorem cell17_arrivals :
    iter 193 584630693650 = 1 ∧ iter 201 5261676242849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584630693650 ↔ P 5261676242849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 200, value 2. -/
theorem cell17_meet : iter 200 584630693650 = iter 200 5261676242849 := by
  decide +kernel
/-- Cell 18 at j = 3871: u = 93347 + 3871*524288 = 2029612195, B = 1169056624402, arrivals 145/202. -/
theorem cell18_arrivals :
    iter 145 1169056624402 = 1 ∧ iter 202 10521509619617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1169056624402 ↔ P 10521509619617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1169056624402 ≠ iter k 10521509619617 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3871: u = 409824419 + 3871*452984832 = 1753914109091, B = 1010254526836498, arrivals 191/272. -/
theorem cell28_arrivals :
    iter 191 1010254526836498 = 1 ∧ iter 272 9092290741528481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1010254526836498 ↔ P 9092290741528481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1010254526836498 ≠ iter k 9092290741528481 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3871: [0, 4, 5, 9, 12, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4459474 ≠ iter k 40135265 ∧
    iter k 71361298 ≠ iter k 642251681 ∧
    iter k 142702354 ≠ iter k 1284321185 ∧
    iter k 2283597586 ≠ iter k 20552378273 ∧
    iter k 18269892370 ≠ iter k 164429031329 ∧
    iter k 36533202706 ≠ iter k 328798824353 ∧
    iter k 73069260562 ≠ iter k 657623345057 ∧
    iter k 1169056624402 ≠ iter k 10521509619617 ∧
    iter k 1010254526836498 ≠ iter k 9092290741528481 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3871

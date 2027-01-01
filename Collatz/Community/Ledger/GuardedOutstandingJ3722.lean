set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3722.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3722, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3722 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3722.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3722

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










/-- Cell 0 at j = 3722: u = 0 + 3722*2 = 7444, B = 4287826, arrivals 119/119. -/
theorem cell0_arrivals :
    iter 119 4287826 = 1 ∧ iter 119 38590433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4287826 ↔ P 38590433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 43, value 45893. -/
theorem cell0_meet : iter 43 4287826 = iter 43 38590433 := by
  decide +kernel
/-- Cell 1 at j = 3722: u = 1 + 3722*4 = 14889, B = 8576146, arrivals 74/101. -/
theorem cell1_arrivals :
    iter 74 8576146 = 1 ∧ iter 101 77185313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8576146 ↔ P 77185313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8576146 ≠ iter k 77185313 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3722: u = 7 + 3722*8 = 29783, B = 17155090, arrivals 102/140. -/
theorem cell2_arrivals :
    iter 102 17155090 = 1 ∧ iter 140 154395809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17155090 ↔ P 154395809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 17155090 = iter 139 154395809 := by
  decide +kernel
/-- Cell 3 at j = 3722: u = 11 + 3722*16 = 59563, B = 34308370, arrivals 179/152. -/
theorem cell3_arrivals :
    iter 179 34308370 = 1 ∧ iter 152 308775329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34308370 ↔ P 308775329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34308370 ≠ iter k 308775329 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3722: u = 19 + 3722*32 = 119123, B = 68614930, arrivals 104/188. -/
theorem cell4_arrivals :
    iter 104 68614930 = 1 ∧ iter 188 617534369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68614930 ↔ P 617534369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 187, value 2. -/
theorem cell4_meet : iter 187 68614930 = iter 187 617534369 := by
  decide +kernel
/-- Cell 5 at j = 3722: u = 3 + 3722*64 = 238211, B = 137209618, arrivals 154/162. -/
theorem cell5_arrivals :
    iter 154 137209618 = 1 ∧ iter 162 1234886561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137209618 ↔ P 1234886561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 161, value 2. -/
theorem cell5_meet : iter 161 137209618 = iter 161 1234886561 := by
  decide +kernel
/-- Cell 6 at j = 3722: u = 99 + 3722*128 = 476515, B = 274472722, arrivals 98/144. -/
theorem cell6_arrivals :
    iter 98 274472722 = 1 ∧ iter 144 2470254497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274472722 ↔ P 2470254497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 143, value 2. -/
theorem cell6_meet : iter 143 274472722 = iter 143 2470254497 := by
  decide +kernel
/-- Cell 7 at j = 3722: u = 35 + 3722*256 = 952867, B = 548851474, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 548851474 = 1 ∧ iter 172 4939663265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548851474 ↔ P 4939663265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 11590409. -/
theorem cell7_meet : iter 23 548851474 = iter 23 4939663265 := by
  decide +kernel
/-- Cell 8 at j = 3722: u = 419 + 3722*512 = 1906083, B = 1097903890, arrivals 203/108. -/
theorem cell8_arrivals :
    iter 203 1097903890 = 1 ∧ iter 108 9881135009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1097903890 ↔ P 9881135009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1097903890 ≠ iter k 9881135009 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3722: u = 675 + 3722*1024 = 3812003, B = 2195713810, arrivals 109/109. -/
theorem cell9_arrivals :
    iter 109 2195713810 = 1 ∧ iter 109 19761424289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2195713810 ↔ P 19761424289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 71, value 15509. -/
theorem cell9_meet : iter 71 2195713810 = iter 71 19761424289 := by
  decide +kernel
/-- Cell 10 at j = 3722: u = 163 + 3722*2048 = 7622819, B = 4390743826, arrivals 251/186. -/
theorem cell10_arrivals :
    iter 251 4390743826 = 1 ∧ iter 186 39516694433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4390743826 ↔ P 39516694433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4390743826 ≠ iter k 39516694433 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3722: u = 1187 + 3722*4096 = 15246499, B = 8781983506, arrivals 176/149. -/
theorem cell11_arrivals :
    iter 176 8781983506 = 1 ∧ iter 149 79037851553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8781983506 ↔ P 79037851553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8781983506 ≠ iter k 79037851553 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3722: u = 7331 + 3722*8192 = 30497955, B = 17566822162, arrivals 169/169. -/
theorem cell12_arrivals :
    iter 169 17566822162 = 1 ∧ iter 169 158101399457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17566822162 ↔ P 158101399457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 86, value 8282. -/
theorem cell12_meet : iter 86 17566822162 = iter 86 158101399457 := by
  decide +kernel
/-- Cell 13 at j = 3722: u = 3235 + 3722*16384 = 60984483, B = 35127062290, arrivals 170/178. -/
theorem cell13_arrivals :
    iter 170 35127062290 = 1 ∧ iter 178 316143560609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35127062290 ↔ P 316143560609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 177, value 2. -/
theorem cell13_meet : iter 177 35127062290 = iter 177 316143560609 := by
  decide +kernel
/-- Cell 14 at j = 3722: u = 11427 + 3722*32768 = 121973923, B = 70256979730, arrivals 106/190. -/
theorem cell14_arrivals :
    iter 106 70256979730 = 1 ∧ iter 190 632312817569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70256979730 ↔ P 632312817569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 189, value 2. -/
theorem cell14_meet : iter 189 70256979730 = iter 189 632312817569 := by
  decide +kernel
/-- Cell 16 at j = 3722: u = 27811 + 3722*131072 = 487877795, B = 281017610002, arrivals 184/116. -/
theorem cell16_arrivals :
    iter 184 281017610002 = 1 ∧ iter 116 2529158490017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281017610002 ↔ P 2529158490017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 183, value 2. -/
theorem cell16_meet : iter 183 281017610002 = iter 183 2529158490017 := by
  decide +kernel
/-- Cell 17 at j = 3722: u = 224419 + 3722*262144 = 975924387, B = 562132446994, arrivals 117/239. -/
theorem cell17_arrivals :
    iter 117 562132446994 = 1 ∧ iter 239 5059192022945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562132446994 ↔ P 5059192022945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 562132446994 = iter 238 5059192022945 := by
  decide +kernel
/-- Cell 18 at j = 3722: u = 93347 + 3722*524288 = 1951493283, B = 1124060131090, arrivals 183/186. -/
theorem cell18_arrivals :
    iter 183 1124060131090 = 1 ∧ iter 186 10116541179809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1124060131090 ↔ P 10116541179809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1124060131090 ≠ iter k 10116541179809 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3722: u = 409824419 + 3722*452984832 = 1686419369123, B = 971377556614930, arrivals 324/245. -/
theorem cell28_arrivals :
    iter 324 971377556614930 = 1 ∧ iter 245 8742398009534369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 971377556614930 ↔ P 8742398009534369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 971377556614930 ≠ iter k 8742398009534369 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3722: [1, 3, 8, 10, 11, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8576146 ≠ iter k 77185313 ∧
    iter k 34308370 ≠ iter k 308775329 ∧
    iter k 1097903890 ≠ iter k 9881135009 ∧
    iter k 4390743826 ≠ iter k 39516694433 ∧
    iter k 8781983506 ≠ iter k 79037851553 ∧
    iter k 1124060131090 ≠ iter k 10116541179809 ∧
    iter k 971377556614930 ≠ iter k 8742398009534369 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3722

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4066.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4066, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4066 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4066.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4066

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










/-- Cell 0 at j = 4066: u = 0 + 4066*2 = 8132, B = 4684114, arrivals 127/119. -/
theorem cell0_arrivals :
    iter 127 4684114 = 1 ∧ iter 119 42157025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4684114 ↔ P 42157025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 126, value 2. -/
theorem cell0_meet : iter 126 4684114 = iter 126 42157025 := by
  decide +kernel
/-- Cell 1 at j = 4066: u = 1 + 4066*4 = 16265, B = 9368722, arrivals 90/128. -/
theorem cell1_arrivals :
    iter 90 9368722 = 1 ∧ iter 128 84318497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9368722 ↔ P 84318497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 127, value 2. -/
theorem cell1_meet : iter 127 9368722 = iter 127 84318497 := by
  decide +kernel
/-- Cell 2 at j = 4066: u = 7 + 4066*8 = 32535, B = 18740242, arrivals 72/129. -/
theorem cell2_arrivals :
    iter 72 18740242 = 1 ∧ iter 129 168662177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18740242 ↔ P 168662177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18740242 ≠ iter k 168662177 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4066: u = 11 + 4066*16 = 65067, B = 37478674, arrivals 138/130. -/
theorem cell3_arrivals :
    iter 138 37478674 = 1 ∧ iter 130 337308065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37478674 ↔ P 337308065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 137, value 2. -/
theorem cell3_meet : iter 137 37478674 = iter 137 337308065 := by
  decide +kernel
/-- Cell 4 at j = 4066: u = 19 + 4066*32 = 130131, B = 74955538, arrivals 93/307. -/
theorem cell4_arrivals :
    iter 93 74955538 = 1 ∧ iter 307 674599841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74955538 ↔ P 674599841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 306, value 2. -/
theorem cell4_meet : iter 306 74955538 = iter 306 674599841 := by
  decide +kernel
/-- Cell 5 at j = 4066: u = 3 + 4066*64 = 260227, B = 149890834, arrivals 132/197. -/
theorem cell5_arrivals :
    iter 132 149890834 = 1 ∧ iter 197 1349017505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149890834 ↔ P 1349017505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 149890834 ≠ iter k 1349017505 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4066: u = 99 + 4066*128 = 520547, B = 299835154, arrivals 217/95. -/
theorem cell6_arrivals :
    iter 217 299835154 = 1 ∧ iter 95 2698516385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299835154 ↔ P 2698516385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 216, value 2. -/
theorem cell6_meet : iter 216 299835154 = iter 216 2698516385 := by
  decide +kernel
/-- Cell 7 at j = 4066: u = 35 + 4066*256 = 1040931, B = 599576338, arrivals 142/110. -/
theorem cell7_arrivals :
    iter 142 599576338 = 1 ∧ iter 110 5396187041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599576338 ↔ P 5396187041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 141, value 2. -/
theorem cell7_meet : iter 141 599576338 = iter 141 5396187041 := by
  decide +kernel
/-- Cell 8 at j = 4066: u = 419 + 4066*512 = 2082211, B = 1199353618, arrivals 127/111. -/
theorem cell8_arrivals :
    iter 127 1199353618 = 1 ∧ iter 111 10794182561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1199353618 ↔ P 10794182561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 126, value 2. -/
theorem cell8_meet : iter 126 1199353618 = iter 126 10794182561 := by
  decide +kernel
/-- Cell 9 at j = 4066: u = 675 + 4066*1024 = 4164259, B = 2398613266, arrivals 144/144. -/
theorem cell9_arrivals :
    iter 144 2398613266 = 1 ∧ iter 144 21587519393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2398613266 ↔ P 21587519393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 69, value 5489066. -/
theorem cell9_meet : iter 69 2398613266 = iter 69 21587519393 := by
  decide +kernel
/-- Cell 10 at j = 4066: u = 163 + 4066*2048 = 8327331, B = 4796542738, arrivals 113/129. -/
theorem cell10_arrivals :
    iter 113 4796542738 = 1 ∧ iter 129 43168884641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4796542738 ↔ P 43168884641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 128, value 2. -/
theorem cell10_meet : iter 128 4796542738 = iter 128 43168884641 := by
  decide +kernel
/-- Cell 11 at j = 4066: u = 1187 + 4066*4096 = 16655523, B = 9593581330, arrivals 249/249. -/
theorem cell11_arrivals :
    iter 249 9593581330 = 1 ∧ iter 249 86342231969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9593581330 ↔ P 86342231969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 67, value 361388. -/
theorem cell11_meet : iter 67 9593581330 = iter 67 86342231969 := by
  decide +kernel
/-- Cell 12 at j = 4066: u = 7331 + 4066*8192 = 33316003, B = 19190017810, arrivals 177/131. -/
theorem cell12_arrivals :
    iter 177 19190017810 = 1 ∧ iter 131 172710160289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19190017810 ↔ P 172710160289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 19190017810 = iter 176 172710160289 := by
  decide +kernel
/-- Cell 13 at j = 4066: u = 3235 + 4066*16384 = 66620579, B = 38373453586, arrivals 132/132. -/
theorem cell13_arrivals :
    iter 132 38373453586 = 1 ∧ iter 132 345361082273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38373453586 ↔ P 345361082273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 77, value 343028. -/
theorem cell13_meet : iter 77 38373453586 = iter 77 345361082273 := by
  decide +kernel
/-- Cell 14 at j = 4066: u = 11427 + 4066*32768 = 133246115, B = 76749762322, arrivals 252/133. -/
theorem cell14_arrivals :
    iter 252 76749762322 = 1 ∧ iter 133 690747860897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76749762322 ↔ P 690747860897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 76749762322 ≠ iter k 690747860897 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4066: u = 27811 + 4066*131072 = 532966563, B = 306988740370, arrivals 135/135. -/
theorem cell16_arrivals :
    iter 135 306988740370 = 1 ∧ iter 135 2762898663329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306988740370 ↔ P 2762898663329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 683738678. -/
theorem cell16_meet : iter 31 306988740370 = iter 31 2762898663329 := by
  decide +kernel
/-- Cell 17 at j = 4066: u = 224419 + 4066*262144 = 1066101923, B = 614074707730, arrivals 120/136. -/
theorem cell17_arrivals :
    iter 120 614074707730 = 1 ∧ iter 136 5526672369569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614074707730 ↔ P 5526672369569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 135, value 2. -/
theorem cell17_meet : iter 135 614074707730 = iter 135 5526672369569 := by
  decide +kernel
/-- Cell 18 at j = 4066: u = 93347 + 4066*524288 = 2131848355, B = 1227944652562, arrivals 153/248. -/
theorem cell18_arrivals :
    iter 153 1227944652562 = 1 ∧ iter 248 11051501873057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1227944652562 ↔ P 11051501873057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1227944652562 ≠ iter k 11051501873057 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4066: u = 409824419 + 4066*452984832 = 1842246151331, B = 1061133783166738, arrivals 234/234. -/
theorem cell28_arrivals :
    iter 234 1061133783166738 = 1 ∧ iter 234 9550204048500641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1061133783166738 ↔ P 9550204048500641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 53, value 99818660846. -/
theorem cell28_meet : iter 53 1061133783166738 = iter 53 9550204048500641 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 4066: [2, 5, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18740242 ≠ iter k 168662177 ∧
    iter k 149890834 ≠ iter k 1349017505 ∧
    iter k 76749762322 ≠ iter k 690747860897 ∧
    iter k 1227944652562 ≠ iter k 11051501873057 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4066

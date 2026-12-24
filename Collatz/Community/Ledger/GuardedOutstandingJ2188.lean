set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2188.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2188, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2188 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2188.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2188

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










/-- Cell 0 at j = 2188: u = 0 + 2188*2 = 4376, B = 2520658, arrivals 96/96. -/
theorem cell0_arrivals :
    iter 96 2520658 = 1 ∧ iter 96 22685921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2520658 ↔ P 22685921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 51, value 2846. -/
theorem cell0_meet : iter 51 2520658 = iter 51 22685921 := by
  decide +kernel
/-- Cell 1 at j = 2188: u = 1 + 2188*4 = 8753, B = 5041810, arrivals 78/162. -/
theorem cell1_arrivals :
    iter 78 5041810 = 1 ∧ iter 162 45376289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5041810 ↔ P 45376289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 161, value 2. -/
theorem cell1_meet : iter 161 5041810 = iter 161 45376289 := by
  decide +kernel
/-- Cell 2 at j = 2188: u = 7 + 2188*8 = 17511, B = 10086418, arrivals 182/117. -/
theorem cell2_arrivals :
    iter 182 10086418 = 1 ∧ iter 117 90777761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10086418 ↔ P 90777761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10086418 ≠ iter k 90777761 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2188: u = 11 + 2188*16 = 35019, B = 20171026, arrivals 145/145. -/
theorem cell3_arrivals :
    iter 145 20171026 = 1 ∧ iter 145 181539233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20171026 ↔ P 181539233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 41, value 95951. -/
theorem cell3_meet : iter 41 20171026 = iter 41 181539233 := by
  decide +kernel
/-- Cell 4 at j = 2188: u = 19 + 2188*32 = 70035, B = 40340242, arrivals 81/81. -/
theorem cell4_arrivals :
    iter 81 40340242 = 1 ∧ iter 81 363062177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40340242 ↔ P 363062177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 52, value 2531. -/
theorem cell4_meet : iter 52 40340242 = iter 52 363062177 := by
  decide +kernel
/-- Cell 5 at j = 2188: u = 3 + 2188*64 = 140035, B = 80660242, arrivals 112/112. -/
theorem cell5_arrivals :
    iter 112 80660242 = 1 ∧ iter 112 725942177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80660242 ↔ P 725942177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 3832535. -/
theorem cell5_meet : iter 25 80660242 = iter 25 725942177 := by
  decide +kernel
/-- Cell 6 at j = 2188: u = 99 + 2188*128 = 280163, B = 161373970, arrivals 224/224. -/
theorem cell6_arrivals :
    iter 224 161373970 = 1 ∧ iter 224 1452365729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161373970 ↔ P 1452365729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 9087536. -/
theorem cell6_meet : iter 20 161373970 = iter 20 1452365729 := by
  decide +kernel
/-- Cell 7 at j = 2188: u = 35 + 2188*256 = 560163, B = 322653970, arrivals 84/84. -/
theorem cell7_arrivals :
    iter 84 322653970 = 1 ∧ iter 84 2903885729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322653970 ↔ P 2903885729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 32301830. -/
theorem cell7_meet : iter 16 322653970 = iter 16 2903885729 := by
  decide +kernel
/-- Cell 8 at j = 2188: u = 419 + 2188*512 = 1120675, B = 645508882, arrivals 226/226. -/
theorem cell8_arrivals :
    iter 226 645508882 = 1 ∧ iter 226 5809579937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 645508882 ↔ P 5809579937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 37, value 202178. -/
theorem cell8_meet : iter 37 645508882 = iter 37 5809579937 := by
  decide +kernel
/-- Cell 9 at j = 2188: u = 675 + 2188*1024 = 2241187, B = 1290923794, arrivals 189/86. -/
theorem cell9_arrivals :
    iter 189 1290923794 = 1 ∧ iter 86 11618314145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1290923794 ↔ P 11618314145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1290923794 ≠ iter k 11618314145 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2188: u = 163 + 2188*2048 = 4481187, B = 2581163794, arrivals 144/144. -/
theorem cell10_arrivals :
    iter 144 2581163794 = 1 ∧ iter 144 23230474145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2581163794 ↔ P 23230474145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 61, value 76826. -/
theorem cell10_meet : iter 61 2581163794 = iter 61 23230474145 := by
  decide +kernel
/-- Cell 11 at j = 2188: u = 1187 + 2188*4096 = 8963235, B = 5162823442, arrivals 172/167. -/
theorem cell11_arrivals :
    iter 172 5162823442 = 1 ∧ iter 167 46465410977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5162823442 ↔ P 46465410977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5162823442 ≠ iter k 46465410977 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2188: u = 7331 + 2188*8192 = 17931427, B = 10328502034, arrivals 108/230. -/
theorem cell12_arrivals :
    iter 108 10328502034 = 1 ∧ iter 230 92956518305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10328502034 ↔ P 92956518305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 229, value 2. -/
theorem cell12_meet : iter 229 10328502034 = iter 229 92956518305 := by
  decide +kernel
/-- Cell 13 at j = 2188: u = 3235 + 2188*16384 = 35851427, B = 20650422034, arrivals 155/155. -/
theorem cell13_arrivals :
    iter 155 20650422034 = 1 ∧ iter 155 185853798305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20650422034 ↔ P 185853798305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 41, value 32743433. -/
theorem cell13_meet : iter 41 20650422034 = iter 41 185853798305 := by
  decide +kernel
/-- Cell 14 at j = 2188: u = 11427 + 2188*32768 = 71707811, B = 41303699218, arrivals 156/121. -/
theorem cell14_arrivals :
    iter 156 41303699218 = 1 ∧ iter 121 371733292961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41303699218 ↔ P 371733292961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 41303699218 ≠ iter k 371733292961 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2188: u = 27811 + 2188*131072 = 286813347, B = 165204487954, arrivals 158/215. -/
theorem cell16_arrivals :
    iter 158 165204487954 = 1 ∧ iter 215 1486840391585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165204487954 ↔ P 1486840391585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 165204487954 ≠ iter k 1486840391585 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2188: u = 224419 + 2188*262144 = 573795491, B = 330506202898, arrivals 132/243. -/
theorem cell17_arrivals :
    iter 132 330506202898 = 1 ∧ iter 243 2974555826081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330506202898 ↔ P 2974555826081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 330506202898 ≠ iter k 2974555826081 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2188: u = 93347 + 2188*524288 = 1147235491, B = 660807642898, arrivals 160/236. -/
theorem cell18_arrivals :
    iter 160 660807642898 = 1 ∧ iter 236 5947268786081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 660807642898 ↔ P 5947268786081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 235, value 2. -/
theorem cell18_meet : iter 235 660807642898 = iter 235 5947268786081 := by
  decide +kernel
/-- Cell 28 at j = 2188: u = 409824419 + 2188*452984832 = 991540636835, B = 571127406817042, arrivals 249/249. -/
theorem cell28_arrivals :
    iter 249 571127406817042 = 1 ∧ iter 249 5140146661353377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571127406817042 ↔ P 5140146661353377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 128, value 23717. -/
theorem cell28_meet : iter 128 571127406817042 = iter 128 5140146661353377 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2188: [2, 9, 11, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10086418 ≠ iter k 90777761 ∧
    iter k 1290923794 ≠ iter k 11618314145 ∧
    iter k 5162823442 ≠ iter k 46465410977 ∧
    iter k 41303699218 ≠ iter k 371733292961 ∧
    iter k 165204487954 ≠ iter k 1486840391585 ∧
    iter k 330506202898 ≠ iter k 2974555826081 :=
  ⟨cell2_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2188

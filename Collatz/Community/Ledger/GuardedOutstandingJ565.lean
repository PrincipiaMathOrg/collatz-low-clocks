set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 565.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 565, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 565 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 565.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ565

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










/-- Cell 0 at j = 565: u = 0 + 565*2 = 1130, B = 650962, arrivals 48/102. -/
theorem cell0_arrivals :
    iter 48 650962 = 1 ∧ iter 102 5858657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 650962 ↔ P 5858657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 101, value 2. -/
theorem cell0_meet : iter 101 650962 = iter 101 5858657 := by
  decide +kernel
/-- Cell 1 at j = 565: u = 1 + 565*4 = 2261, B = 1302418, arrivals 160/160. -/
theorem cell1_arrivals :
    iter 160 1302418 = 1 ∧ iter 160 11721761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1302418 ↔ P 11721761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 85, value 299. -/
theorem cell1_meet : iter 85 1302418 = iter 85 11721761 := by
  decide +kernel
/-- Cell 2 at j = 565: u = 7 + 565*8 = 4527, B = 2607634, arrivals 69/161. -/
theorem cell2_arrivals :
    iter 69 2607634 = 1 ∧ iter 161 23468705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2607634 ↔ P 23468705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 160, value 2. -/
theorem cell2_meet : iter 160 2607634 = iter 160 23468705 := by
  decide +kernel
/-- Cell 3 at j = 565: u = 11 + 565*16 = 9051, B = 5213458, arrivals 162/162. -/
theorem cell3_arrivals :
    iter 162 5213458 = 1 ∧ iter 162 46921121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5213458 ↔ P 46921121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 1254062. -/
theorem cell3_meet : iter 29 5213458 = iter 29 46921121 := by
  decide +kernel
/-- Cell 4 at j = 565: u = 19 + 565*32 = 18099, B = 10425106, arrivals 144/136. -/
theorem cell4_arrivals :
    iter 144 10425106 = 1 ∧ iter 136 93825953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10425106 ↔ P 93825953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 143, value 2. -/
theorem cell4_meet : iter 143 10425106 = iter 143 93825953 := by
  decide +kernel
/-- Cell 5 at j = 565: u = 3 + 565*64 = 36163, B = 20829970, arrivals 164/145. -/
theorem cell5_arrivals :
    iter 164 20829970 = 1 ∧ iter 145 187469729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20829970 ↔ P 187469729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 20829970 ≠ iter k 187469729 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 565: u = 99 + 565*128 = 72419, B = 41713426, arrivals 135/127. -/
theorem cell6_arrivals :
    iter 135 41713426 = 1 ∧ iter 127 375420833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41713426 ↔ P 375420833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 134, value 2. -/
theorem cell6_meet : iter 134 41713426 = iter 134 375420833 := by
  decide +kernel
/-- Cell 7 at j = 565: u = 35 + 565*256 = 144675, B = 83332882, arrivals 193/90. -/
theorem cell7_arrivals :
    iter 193 83332882 = 1 ∧ iter 90 749995937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83332882 ↔ P 749995937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 83332882 ≠ iter k 749995937 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 565: u = 419 + 565*512 = 289699, B = 166866706, arrivals 213/75. -/
theorem cell8_arrivals :
    iter 213 166866706 = 1 ∧ iter 75 1501800353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166866706 ↔ P 1501800353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 212, value 2. -/
theorem cell8_meet : iter 212 166866706 = iter 212 1501800353 := by
  decide +kernel
/-- Cell 9 at j = 565: u = 675 + 565*1024 = 579235, B = 333639442, arrivals 138/214. -/
theorem cell9_arrivals :
    iter 138 333639442 = 1 ∧ iter 214 3002754977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333639442 ↔ P 3002754977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 213, value 2. -/
theorem cell9_meet : iter 213 333639442 = iter 213 3002754977 := by
  decide +kernel
/-- Cell 10 at j = 565: u = 163 + 565*2048 = 1157283, B = 666595090, arrivals 126/126. -/
theorem cell10_arrivals :
    iter 126 666595090 = 1 ∧ iter 126 5999355809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 666595090 ↔ P 5999355809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 85, value 458156. -/
theorem cell10_meet : iter 85 666595090 = iter 85 5999355809 := by
  decide +kernel
/-- Cell 11 at j = 565: u = 1187 + 565*4096 = 2315427, B = 1333686034, arrivals 143/208. -/
theorem cell11_arrivals :
    iter 143 1333686034 = 1 ∧ iter 208 12003174305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1333686034 ↔ P 12003174305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1333686034 ≠ iter k 12003174305 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 565: u = 7331 + 565*8192 = 4635811, B = 2670227218, arrivals 171/209. -/
theorem cell12_arrivals :
    iter 171 2670227218 = 1 ∧ iter 209 24032044961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2670227218 ↔ P 24032044961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 208, value 2. -/
theorem cell12_meet : iter 208 2670227218 = iter 208 24032044961 := by
  decide +kernel
/-- Cell 13 at j = 565: u = 3235 + 565*16384 = 9260195, B = 5333872402, arrivals 115/80. -/
theorem cell13_arrivals :
    iter 115 5333872402 = 1 ∧ iter 80 48004851617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5333872402 ↔ P 48004851617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5333872402 ≠ iter k 48004851617 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 565: u = 11427 + 565*32768 = 18525347, B = 10670599954, arrivals 97/200. -/
theorem cell14_arrivals :
    iter 97 10670599954 = 1 ∧ iter 200 96035399585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10670599954 ↔ P 96035399585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 10670599954 ≠ iter k 96035399585 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 565: u = 27811 + 565*131072 = 74083491, B = 42672090898, arrivals 164/145. -/
theorem cell16_arrivals :
    iter 164 42672090898 = 1 ∧ iter 145 384048818081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42672090898 ↔ P 384048818081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 42672090898 ≠ iter k 384048818081 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 565: u = 224419 + 565*262144 = 148335779, B = 85441408786, arrivals 84/184. -/
theorem cell17_arrivals :
    iter 84 85441408786 = 1 ∧ iter 184 768972679073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85441408786 ↔ P 768972679073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 183, value 2. -/
theorem cell17_meet : iter 183 85441408786 = iter 183 768972679073 := by
  decide +kernel
/-- Cell 18 at j = 565: u = 93347 + 565*524288 = 296316067, B = 170678054674, arrivals 120/147. -/
theorem cell18_arrivals :
    iter 120 170678054674 = 1 ∧ iter 147 1536102492065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170678054674 ↔ P 1536102492065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 170678054674 ≠ iter k 1536102492065 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 565: u = 409824419 + 565*452984832 = 256346254499, B = 147655442591506, arrivals 155/155. -/
theorem cell28_arrivals :
    iter 155 147655442591506 = 1 ∧ iter 155 1328898983323553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147655442591506 ↔ P 1328898983323553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 17342470460. -/
theorem cell28_meet : iter 40 147655442591506 = iter 40 1328898983323553 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 565: [5, 7, 11, 13, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 20829970 ≠ iter k 187469729 ∧
    iter k 83332882 ≠ iter k 749995937 ∧
    iter k 1333686034 ≠ iter k 12003174305 ∧
    iter k 5333872402 ≠ iter k 48004851617 ∧
    iter k 10670599954 ≠ iter k 96035399585 ∧
    iter k 42672090898 ≠ iter k 384048818081 ∧
    iter k 170678054674 ≠ iter k 1536102492065 :=
  ⟨cell5_never_meet k, cell7_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ565

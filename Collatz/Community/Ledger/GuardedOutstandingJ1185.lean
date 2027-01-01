set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1185.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1185, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1185 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1185.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1185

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










/-- Cell 0 at j = 1185: u = 0 + 1185*2 = 2370, B = 1365202, arrivals 65/241. -/
theorem cell0_arrivals :
    iter 65 1365202 = 1 ∧ iter 241 12286817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1365202 ↔ P 12286817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 240, value 2. -/
theorem cell0_meet : iter 240 1365202 = iter 240 12286817 := by
  decide +kernel
/-- Cell 1 at j = 1185: u = 1 + 1185*4 = 4741, B = 2730898, arrivals 188/131. -/
theorem cell1_arrivals :
    iter 188 2730898 = 1 ∧ iter 131 24578081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2730898 ↔ P 24578081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2730898 ≠ iter k 24578081 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1185: u = 7 + 1185*8 = 9487, B = 5464594, arrivals 105/170. -/
theorem cell2_arrivals :
    iter 105 5464594 = 1 ∧ iter 170 49181345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5464594 ↔ P 49181345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5464594 ≠ iter k 49181345 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1185: u = 11 + 1185*16 = 18971, B = 10927378, arrivals 152/79. -/
theorem cell3_arrivals :
    iter 152 10927378 = 1 ∧ iter 79 98346401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10927378 ↔ P 98346401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10927378 ≠ iter k 98346401 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1185: u = 19 + 1185*32 = 37939, B = 21852946, arrivals 145/129. -/
theorem cell4_arrivals :
    iter 145 21852946 = 1 ∧ iter 129 196676513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21852946 ↔ P 196676513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 21852946 = iter 144 196676513 := by
  decide +kernel
/-- Cell 5 at j = 1185: u = 3 + 1185*64 = 75843, B = 43685650, arrivals 108/154. -/
theorem cell5_arrivals :
    iter 108 43685650 = 1 ∧ iter 154 393170849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43685650 ↔ P 393170849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 43685650 = iter 153 393170849 := by
  decide +kernel
/-- Cell 6 at j = 1185: u = 99 + 1185*128 = 151779, B = 87424786, arrivals 136/215. -/
theorem cell6_arrivals :
    iter 136 87424786 = 1 ∧ iter 215 786823073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87424786 ↔ P 786823073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 87424786 ≠ iter k 786823073 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1185: u = 35 + 1185*256 = 303395, B = 174755602, arrivals 194/194. -/
theorem cell7_arrivals :
    iter 194 174755602 = 1 ∧ iter 194 1572800417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174755602 ↔ P 1572800417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 26242940. -/
theorem cell7_meet : iter 17 174755602 = iter 17 1572800417 := by
  decide +kernel
/-- Cell 8 at j = 1185: u = 419 + 1185*512 = 607139, B = 349712146, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 349712146 = 1 ∧ iter 138 3147409313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349712146 ↔ P 3147409313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 44310422. -/
theorem cell8_meet : iter 22 349712146 = iter 22 3147409313 := by
  decide +kernel
/-- Cell 9 at j = 1185: u = 675 + 1185*1024 = 1214115, B = 699330322, arrivals 120/139. -/
theorem cell9_arrivals :
    iter 120 699330322 = 1 ∧ iter 139 6293972897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 699330322 ↔ P 6293972897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 699330322 ≠ iter k 6293972897 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1185: u = 163 + 1185*2048 = 2427043, B = 1397976850, arrivals 75/197. -/
theorem cell10_arrivals :
    iter 75 1397976850 = 1 ∧ iter 197 12581791649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1397976850 ↔ P 12581791649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 196, value 2. -/
theorem cell10_meet : iter 196 1397976850 = iter 196 12581791649 := by
  decide +kernel
/-- Cell 11 at j = 1185: u = 1187 + 1185*4096 = 4854947, B = 2796449554, arrivals 160/160. -/
theorem cell11_arrivals :
    iter 160 2796449554 = 1 ∧ iter 160 25168045985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2796449554 ↔ P 25168045985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 56055368. -/
theorem cell11_meet : iter 31 2796449554 = iter 31 25168045985 := by
  decide +kernel
/-- Cell 12 at j = 1185: u = 7331 + 1185*8192 = 9714851, B = 5595754258, arrivals 142/180. -/
theorem cell12_arrivals :
    iter 142 5595754258 = 1 ∧ iter 180 50361788321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5595754258 ↔ P 50361788321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 179, value 2. -/
theorem cell12_meet : iter 179 5595754258 = iter 179 50361788321 := by
  decide +kernel
/-- Cell 13 at j = 1185: u = 3235 + 1185*16384 = 19418275, B = 11184926482, arrivals 138/211. -/
theorem cell13_arrivals :
    iter 138 11184926482 = 1 ∧ iter 211 100664338337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11184926482 ↔ P 100664338337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11184926482 ≠ iter k 100664338337 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1185: u = 11427 + 1185*32768 = 38841507, B = 22372708114, arrivals 209/171. -/
theorem cell14_arrivals :
    iter 209 22372708114 = 1 ∧ iter 171 201354373025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22372708114 ↔ P 201354373025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 22372708114 = iter 208 201354373025 := by
  decide +kernel
/-- Cell 16 at j = 1185: u = 27811 + 1185*131072 = 155348131, B = 89480523538, arrivals 184/225. -/
theorem cell16_arrivals :
    iter 184 89480523538 = 1 ∧ iter 225 805324711841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89480523538 ↔ P 805324711841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 89480523538 ≠ iter k 805324711841 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1185: u = 224419 + 1185*262144 = 310865059, B = 179058274066, arrivals 280/280. -/
theorem cell17_arrivals :
    iter 280 179058274066 = 1 ∧ iter 280 1611524466593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179058274066 ↔ P 1611524466593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 108, value 288767. -/
theorem cell17_meet : iter 108 179058274066 = iter 108 1611524466593 := by
  decide +kernel
/-- Cell 18 at j = 1185: u = 93347 + 1185*524288 = 621374627, B = 357911785234, arrivals 143/143. -/
theorem cell18_arrivals :
    iter 143 357911785234 = 1 ∧ iter 143 3221206067105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357911785234 ↔ P 3221206067105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 90, value 94907. -/
theorem cell18_meet : iter 90 357911785234 = iter 90 3221206067105 := by
  decide +kernel
/-- Cell 28 at j = 1185: u = 409824419 + 1185*452984832 = 537196850339, B = 309425385795346, arrivals 183/232. -/
theorem cell28_arrivals :
    iter 183 309425385795346 = 1 ∧ iter 232 2784828472158113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309425385795346 ↔ P 2784828472158113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 309425385795346 ≠ iter k 2784828472158113 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1185: [1, 2, 3, 6, 9, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2730898 ≠ iter k 24578081 ∧
    iter k 5464594 ≠ iter k 49181345 ∧
    iter k 10927378 ≠ iter k 98346401 ∧
    iter k 87424786 ≠ iter k 786823073 ∧
    iter k 699330322 ≠ iter k 6293972897 ∧
    iter k 11184926482 ≠ iter k 100664338337 ∧
    iter k 89480523538 ≠ iter k 805324711841 ∧
    iter k 309425385795346 ≠ iter k 2784828472158113 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1185

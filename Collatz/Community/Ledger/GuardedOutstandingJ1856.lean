set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1856.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1856, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1856 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1856.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1856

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










/-- Cell 0 at j = 1856: u = 0 + 1856*2 = 3712, B = 2138194, arrivals 156/118. -/
theorem cell0_arrivals :
    iter 156 2138194 = 1 ∧ iter 118 19243745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2138194 ↔ P 19243745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 155, value 2. -/
theorem cell0_meet : iter 155 2138194 = iter 155 19243745 := by
  decide +kernel
/-- Cell 1 at j = 1856: u = 1 + 1856*4 = 7425, B = 4276882, arrivals 57/119. -/
theorem cell1_arrivals :
    iter 57 4276882 = 1 ∧ iter 119 38491937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4276882 ↔ P 38491937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 118, value 2. -/
theorem cell1_meet : iter 118 4276882 = iter 118 38491937 := by
  decide +kernel
/-- Cell 2 at j = 1856: u = 7 + 1856*8 = 14855, B = 8556562, arrivals 69/123. -/
theorem cell2_arrivals :
    iter 69 8556562 = 1 ∧ iter 123 77009057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8556562 ↔ P 77009057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 122, value 2. -/
theorem cell2_meet : iter 122 8556562 = iter 122 77009057 := by
  decide +kernel
/-- Cell 3 at j = 1856: u = 11 + 1856*16 = 29707, B = 17111314, arrivals 121/124. -/
theorem cell3_arrivals :
    iter 121 17111314 = 1 ∧ iter 124 154001825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17111314 ↔ P 154001825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17111314 ≠ iter k 154001825 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1856: u = 19 + 1856*32 = 59411, B = 34220818, arrivals 160/122. -/
theorem cell4_arrivals :
    iter 160 34220818 = 1 ∧ iter 122 307987361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34220818 ↔ P 307987361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 159, value 2. -/
theorem cell4_meet : iter 159 34220818 = iter 159 307987361 := by
  decide +kernel
/-- Cell 5 at j = 1856: u = 3 + 1856*64 = 118787, B = 68421394, arrivals 123/123. -/
theorem cell5_arrivals :
    iter 123 68421394 = 1 ∧ iter 123 615792545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68421394 ↔ P 615792545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 7706099. -/
theorem cell5_meet : iter 19 68421394 = iter 19 615792545 := by
  decide +kernel
/-- Cell 6 at j = 1856: u = 99 + 1856*128 = 237667, B = 136896274, arrivals 97/124. -/
theorem cell6_arrivals :
    iter 97 136896274 = 1 ∧ iter 124 1232066465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136896274 ↔ P 1232066465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 136896274 ≠ iter k 1232066465 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1856: u = 35 + 1856*256 = 475171, B = 273698578, arrivals 125/125. -/
theorem cell7_arrivals :
    iter 125 273698578 = 1 ∧ iter 125 2463287201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273698578 ↔ P 2463287201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 27400763. -/
theorem cell7_meet : iter 16 273698578 = iter 16 2463287201 := by
  decide +kernel
/-- Cell 8 at j = 1856: u = 419 + 1856*512 = 950691, B = 547598098, arrivals 107/107. -/
theorem cell8_arrivals :
    iter 107 547598098 = 1 ∧ iter 107 4928382881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547598098 ↔ P 4928382881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 41116232. -/
theorem cell8_meet : iter 18 547598098 = iter 18 4928382881 := by
  decide +kernel
/-- Cell 9 at j = 1856: u = 675 + 1856*1024 = 1901219, B = 1095102226, arrivals 127/314. -/
theorem cell9_arrivals :
    iter 127 1095102226 = 1 ∧ iter 314 9855920033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1095102226 ↔ P 9855920033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1095102226 ≠ iter k 9855920033 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1856: u = 163 + 1856*2048 = 3801251, B = 2189520658, arrivals 109/231. -/
theorem cell10_arrivals :
    iter 109 2189520658 = 1 ∧ iter 231 19705685921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2189520658 ↔ P 19705685921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 230, value 2. -/
theorem cell10_meet : iter 230 2189520658 = iter 230 19705685921 := by
  decide +kernel
/-- Cell 11 at j = 1856: u = 1187 + 1856*4096 = 7603363, B = 4379537170, arrivals 78/178. -/
theorem cell11_arrivals :
    iter 78 4379537170 = 1 ∧ iter 178 39415834529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4379537170 ↔ P 39415834529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 177, value 2. -/
theorem cell11_meet : iter 177 4379537170 = iter 177 39415834529 := by
  decide +kernel
/-- Cell 12 at j = 1856: u = 7331 + 1856*8192 = 15211683, B = 8761929490, arrivals 95/149. -/
theorem cell12_arrivals :
    iter 95 8761929490 = 1 ∧ iter 149 78857365409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8761929490 ↔ P 78857365409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 148, value 2. -/
theorem cell12_meet : iter 148 8761929490 = iter 148 78857365409 := by
  decide +kernel
/-- Cell 13 at j = 1856: u = 3235 + 1856*16384 = 30411939, B = 17517276946, arrivals 131/164. -/
theorem cell13_arrivals :
    iter 131 17517276946 = 1 ∧ iter 164 157655492513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17517276946 ↔ P 157655492513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17517276946 ≠ iter k 157655492513 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1856: u = 11427 + 1856*32768 = 60828835, B = 35037409042, arrivals 151/113. -/
theorem cell14_arrivals :
    iter 151 35037409042 = 1 ∧ iter 113 315336681377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35037409042 ↔ P 315336681377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 150, value 2. -/
theorem cell14_meet : iter 150 35037409042 = iter 150 315336681377 := by
  decide +kernel
/-- Cell 16 at j = 1856: u = 27811 + 1856*131072 = 243297443, B = 140139327250, arrivals 199/199. -/
theorem cell16_arrivals :
    iter 199 140139327250 = 1 ∧ iter 199 1261253945249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140139327250 ↔ P 1261253945249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 66, value 3519335. -/
theorem cell16_meet : iter 66 140139327250 = iter 66 1261253945249 := by
  decide +kernel
/-- Cell 17 at j = 1856: u = 224419 + 1856*262144 = 486763683, B = 280375881490, arrivals 135/211. -/
theorem cell17_arrivals :
    iter 135 280375881490 = 1 ∧ iter 211 2523382933409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280375881490 ↔ P 2523382933409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 210, value 2. -/
theorem cell17_meet : iter 210 280375881490 = iter 210 2523382933409 := by
  decide +kernel
/-- Cell 18 at j = 1856: u = 93347 + 1856*524288 = 973171875, B = 560547000082, arrivals 136/136. -/
theorem cell18_arrivals :
    iter 136 560547000082 = 1 ∧ iter 136 5044923000737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560547000082 ↔ P 5044923000737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 48, value 62494220. -/
theorem cell18_meet : iter 48 560547000082 = iter 48 5044923000737 := by
  decide +kernel
/-- Cell 28 at j = 1856: u = 409824419 + 1856*452984832 = 841149672611, B = 484502211424018, arrivals 190/190. -/
theorem cell28_arrivals :
    iter 190 484502211424018 = 1 ∧ iter 190 4360519902816161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484502211424018 ↔ P 4360519902816161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 128038266443. -/
theorem cell28_meet : iter 42 484502211424018 = iter 42 4360519902816161 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1856: [3, 6, 9, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17111314 ≠ iter k 154001825 ∧
    iter k 136896274 ≠ iter k 1232066465 ∧
    iter k 1095102226 ≠ iter k 9855920033 ∧
    iter k 17517276946 ≠ iter k 157655492513 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1856

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 492.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 492, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 492 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 492.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ492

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










/-- Cell 0 at j = 492: u = 0 + 492*2 = 984, B = 566866, arrivals 59/246. -/
theorem cell0_arrivals :
    iter 59 566866 = 1 ∧ iter 246 5101793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566866 ↔ P 5101793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 566866 ≠ iter k 5101793 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 492: u = 1 + 492*4 = 1969, B = 1134226, arrivals 60/163. -/
theorem cell1_arrivals :
    iter 60 1134226 = 1 ∧ iter 163 10208033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1134226 ↔ P 10208033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1134226 ≠ iter k 10208033 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 492: u = 7 + 492*8 = 3943, B = 2271250, arrivals 80/118. -/
theorem cell2_arrivals :
    iter 80 2271250 = 1 ∧ iter 118 20441249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2271250 ↔ P 20441249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 117, value 2. -/
theorem cell2_meet : iter 117 2271250 = iter 117 20441249 := by
  decide +kernel
/-- Cell 3 at j = 492: u = 11 + 492*16 = 7883, B = 4540690, arrivals 138/141. -/
theorem cell3_arrivals :
    iter 138 4540690 = 1 ∧ iter 141 40866209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4540690 ↔ P 40866209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4540690 ≠ iter k 40866209 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 492: u = 19 + 492*32 = 15763, B = 9079570, arrivals 90/93. -/
theorem cell4_arrivals :
    iter 90 9079570 = 1 ∧ iter 93 81716129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9079570 ↔ P 81716129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 9079570 ≠ iter k 81716129 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 492: u = 3 + 492*64 = 31491, B = 18138898, arrivals 67/167. -/
theorem cell5_arrivals :
    iter 67 18138898 = 1 ∧ iter 167 163250081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18138898 ↔ P 163250081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 166, value 2. -/
theorem cell5_meet : iter 166 18138898 = iter 166 163250081 := by
  decide +kernel
/-- Cell 6 at j = 492: u = 99 + 492*128 = 63075, B = 36331282, arrivals 144/168. -/
theorem cell6_arrivals :
    iter 144 36331282 = 1 ∧ iter 168 326981537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36331282 ↔ P 326981537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 167, value 2. -/
theorem cell6_meet : iter 167 36331282 = iter 167 326981537 := by
  decide +kernel
/-- Cell 7 at j = 492: u = 35 + 492*256 = 125987, B = 72568594, arrivals 93/93. -/
theorem cell7_arrivals :
    iter 93 72568594 = 1 ∧ iter 93 653117345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72568594 ↔ P 653117345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 7265054. -/
theorem cell7_meet : iter 16 72568594 = iter 16 653117345 := by
  decide +kernel
/-- Cell 8 at j = 492: u = 419 + 492*512 = 252323, B = 145338130, arrivals 94/132. -/
theorem cell8_arrivals :
    iter 94 145338130 = 1 ∧ iter 132 1308043169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145338130 ↔ P 1308043169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 131, value 2. -/
theorem cell8_meet : iter 131 145338130 = iter 131 1308043169 := by
  decide +kernel
/-- Cell 9 at j = 492: u = 675 + 492*1024 = 504483, B = 290582290, arrivals 98/95. -/
theorem cell9_arrivals :
    iter 98 290582290 = 1 ∧ iter 95 2615240609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290582290 ↔ P 2615240609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 290582290 ≠ iter k 2615240609 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 492: u = 163 + 492*2048 = 1007779, B = 580480786, arrivals 172/145. -/
theorem cell10_arrivals :
    iter 172 580480786 = 1 ∧ iter 145 5224327073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580480786 ↔ P 5224327073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 580480786 ≠ iter k 5224327073 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 492: u = 1187 + 492*4096 = 2016419, B = 1161457426, arrivals 135/165. -/
theorem cell11_arrivals :
    iter 135 1161457426 = 1 ∧ iter 165 10453116833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1161457426 ↔ P 10453116833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 164, value 2. -/
theorem cell11_meet : iter 164 1161457426 = iter 164 10453116833 := by
  decide +kernel
/-- Cell 12 at j = 492: u = 7331 + 492*8192 = 4037795, B = 2325770002, arrivals 136/136. -/
theorem cell12_arrivals :
    iter 136 2325770002 = 1 ∧ iter 136 20931930017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2325770002 ↔ P 20931930017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 105, value 371. -/
theorem cell12_meet : iter 105 2325770002 = iter 105 20931930017 := by
  decide +kernel
/-- Cell 13 at j = 492: u = 3235 + 492*16384 = 8064163, B = 4644957970, arrivals 175/240. -/
theorem cell13_arrivals :
    iter 175 4644957970 = 1 ∧ iter 240 41804621729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4644957970 ↔ P 41804621729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4644957970 ≠ iter k 41804621729 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 492: u = 11427 + 492*32768 = 16133283, B = 9292771090, arrivals 176/279. -/
theorem cell14_arrivals :
    iter 176 9292771090 = 1 ∧ iter 279 83634939809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9292771090 ↔ P 83634939809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 9292771090 ≠ iter k 83634939809 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 492: u = 27811 + 492*131072 = 64515235, B = 37160775442, arrivals 140/151. -/
theorem cell16_arrivals :
    iter 140 37160775442 = 1 ∧ iter 151 334446978977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37160775442 ↔ P 334446978977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 37160775442 ≠ iter k 334446978977 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 492: u = 224419 + 492*262144 = 129199267, B = 74418777874, arrivals 160/160. -/
theorem cell17_arrivals :
    iter 160 74418777874 = 1 ∧ iter 160 669769000865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74418777874 ↔ P 669769000865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 154, value 20. -/
theorem cell17_meet : iter 154 74418777874 = iter 154 669769000865 := by
  decide +kernel
/-- Cell 18 at j = 492: u = 93347 + 492*524288 = 258043043, B = 148632792850, arrivals 245/245. -/
theorem cell18_arrivals :
    iter 245 148632792850 = 1 ∧ iter 245 1337695135649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148632792850 ↔ P 1337695135649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 46, value 66283049. -/
theorem cell18_meet : iter 46 148632792850 = iter 46 1337695135649 := by
  decide +kernel
/-- Cell 28 at j = 492: u = 409824419 + 492*452984832 = 223278361763, B = 128608336375570, arrivals 147/261. -/
theorem cell28_arrivals :
    iter 147 128608336375570 = 1 ∧ iter 261 1157475027380129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128608336375570 ↔ P 1157475027380129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 260, value 2. -/
theorem cell28_meet : iter 260 128608336375570 = iter 260 1157475027380129 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 492: [0, 1, 3, 4, 9, 10, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 566866 ≠ iter k 5101793 ∧
    iter k 1134226 ≠ iter k 10208033 ∧
    iter k 4540690 ≠ iter k 40866209 ∧
    iter k 9079570 ≠ iter k 81716129 ∧
    iter k 290582290 ≠ iter k 2615240609 ∧
    iter k 580480786 ≠ iter k 5224327073 ∧
    iter k 4644957970 ≠ iter k 41804621729 ∧
    iter k 9292771090 ≠ iter k 83634939809 ∧
    iter k 37160775442 ≠ iter k 334446978977 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ492

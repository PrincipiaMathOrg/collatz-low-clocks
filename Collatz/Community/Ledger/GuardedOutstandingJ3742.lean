set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3742.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3742, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3742 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3742.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3742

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










/-- Cell 0 at j = 3742: u = 0 + 3742*2 = 7484, B = 4310866, arrivals 157/157. -/
theorem cell0_arrivals :
    iter 157 4310866 = 1 ∧ iter 157 38797793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4310866 ↔ P 38797793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 27, value 4147787. -/
theorem cell0_meet : iter 27 4310866 = iter 27 38797793 := by
  decide +kernel
/-- Cell 1 at j = 3742: u = 1 + 3742*4 = 14969, B = 8622226, arrivals 204/158. -/
theorem cell1_arrivals :
    iter 204 8622226 = 1 ∧ iter 158 77600033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8622226 ↔ P 77600033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 203, value 2. -/
theorem cell1_meet : iter 203 8622226 = iter 203 77600033 := by
  decide +kernel
/-- Cell 2 at j = 3742: u = 7 + 3742*8 = 29943, B = 17247250, arrivals 178/167. -/
theorem cell2_arrivals :
    iter 178 17247250 = 1 ∧ iter 167 155225249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17247250 ↔ P 155225249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17247250 ≠ iter k 155225249 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3742: u = 11 + 3742*16 = 59883, B = 34492690, arrivals 160/122. -/
theorem cell3_arrivals :
    iter 160 34492690 = 1 ∧ iter 122 310434209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34492690 ↔ P 310434209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 34492690 = iter 159 310434209 := by
  decide +kernel
/-- Cell 4 at j = 3742: u = 19 + 3742*32 = 119763, B = 68983570, arrivals 142/123. -/
theorem cell4_arrivals :
    iter 142 68983570 = 1 ∧ iter 123 620852129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68983570 ↔ P 620852129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 68983570 ≠ iter k 620852129 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3742: u = 3 + 3742*64 = 239491, B = 137946898, arrivals 116/162. -/
theorem cell5_arrivals :
    iter 116 137946898 = 1 ∧ iter 162 1241522081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137946898 ↔ P 1241522081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 161, value 2. -/
theorem cell5_meet : iter 161 137946898 = iter 161 1241522081 := by
  decide +kernel
/-- Cell 6 at j = 3742: u = 99 + 3742*128 = 479075, B = 275947282, arrivals 125/163. -/
theorem cell6_arrivals :
    iter 125 275947282 = 1 ∧ iter 163 2483525537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275947282 ↔ P 2483525537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 162, value 2. -/
theorem cell6_meet : iter 162 275947282 = iter 162 2483525537 := by
  decide +kernel
/-- Cell 7 at j = 3742: u = 35 + 3742*256 = 957987, B = 551800594, arrivals 164/88. -/
theorem cell7_arrivals :
    iter 164 551800594 = 1 ∧ iter 88 4966205345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551800594 ↔ P 4966205345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 163, value 2. -/
theorem cell7_meet : iter 163 551800594 = iter 163 4966205345 := by
  decide +kernel
/-- Cell 8 at j = 3742: u = 419 + 3742*512 = 1916323, B = 1103802130, arrivals 92/92. -/
theorem cell8_arrivals :
    iter 92 1103802130 = 1 ∧ iter 92 9934219169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1103802130 ↔ P 9934219169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 124317956. -/
theorem cell8_meet : iter 19 1103802130 = iter 19 9934219169 := by
  decide +kernel
/-- Cell 9 at j = 3742: u = 675 + 3742*1024 = 3832483, B = 2207510290, arrivals 93/142. -/
theorem cell9_arrivals :
    iter 93 2207510290 = 1 ∧ iter 142 19867592609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2207510290 ↔ P 19867592609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2207510290 ≠ iter k 19867592609 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3742: u = 163 + 3742*2048 = 7663779, B = 4414336786, arrivals 316/167. -/
theorem cell10_arrivals :
    iter 316 4414336786 = 1 ∧ iter 167 39729031073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4414336786 ↔ P 39729031073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4414336786 ≠ iter k 39729031073 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3742: u = 1187 + 3742*4096 = 15328419, B = 8829169426, arrivals 214/225. -/
theorem cell11_arrivals :
    iter 214 8829169426 = 1 ∧ iter 225 79462524833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8829169426 ↔ P 79462524833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8829169426 ≠ iter k 79462524833 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3742: u = 7331 + 3742*8192 = 30661795, B = 17661194002, arrivals 131/96. -/
theorem cell12_arrivals :
    iter 131 17661194002 = 1 ∧ iter 96 158950746017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17661194002 ↔ P 158950746017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17661194002 ≠ iter k 158950746017 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3742: u = 3235 + 3742*16384 = 61312163, B = 35315805970, arrivals 146/146. -/
theorem cell13_arrivals :
    iter 146 35315805970 = 1 ∧ iter 146 317842253729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35315805970 ↔ P 317842253729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 91, value 3413360. -/
theorem cell13_meet : iter 91 35315805970 = iter 91 317842253729 := by
  decide +kernel
/-- Cell 14 at j = 3742: u = 11427 + 3742*32768 = 122629283, B = 70634467090, arrivals 182/147. -/
theorem cell14_arrivals :
    iter 182 70634467090 = 1 ∧ iter 147 635710203809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70634467090 ↔ P 635710203809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 70634467090 ≠ iter k 635710203809 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3742: u = 27811 + 3742*131072 = 490499235, B = 282527559442, arrivals 219/230. -/
theorem cell16_arrivals :
    iter 219 282527559442 = 1 ∧ iter 230 2542748034977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282527559442 ↔ P 2542748034977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 282527559442 ≠ iter k 2542748034977 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3742: u = 224419 + 3742*262144 = 981167267, B = 565152345874, arrivals 136/174. -/
theorem cell17_arrivals :
    iter 136 565152345874 = 1 ∧ iter 174 5086371112865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565152345874 ↔ P 5086371112865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 173, value 2. -/
theorem cell17_meet : iter 173 565152345874 = iter 173 5086371112865 := by
  decide +kernel
/-- Cell 18 at j = 3742: u = 93347 + 3742*524288 = 1961979043, B = 1130099928850, arrivals 175/151. -/
theorem cell18_arrivals :
    iter 175 1130099928850 = 1 ∧ iter 151 10170899359649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1130099928850 ↔ P 10170899359649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 174, value 2. -/
theorem cell18_meet : iter 174 1130099928850 = iter 174 10170899359649 := by
  decide +kernel
/-- Cell 28 at j = 3742: u = 409824419 + 3742*452984832 = 1695479065763, B = 976595941879570, arrivals 237/237. -/
theorem cell28_arrivals :
    iter 237 976595941879570 = 1 ∧ iter 237 8789363476916129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 976595941879570 ↔ P 8789363476916129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 136, value 28062308. -/
theorem cell28_meet : iter 136 976595941879570 = iter 136 8789363476916129 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3742: [2, 4, 9, 10, 11, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17247250 ≠ iter k 155225249 ∧
    iter k 68983570 ≠ iter k 620852129 ∧
    iter k 2207510290 ≠ iter k 19867592609 ∧
    iter k 4414336786 ≠ iter k 39729031073 ∧
    iter k 8829169426 ≠ iter k 79462524833 ∧
    iter k 17661194002 ≠ iter k 158950746017 ∧
    iter k 70634467090 ≠ iter k 635710203809 ∧
    iter k 282527559442 ≠ iter k 2542748034977 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3742

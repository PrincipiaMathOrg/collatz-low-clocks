set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1709.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1709, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1709 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1709.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1709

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










/-- Cell 0 at j = 1709: u = 0 + 1709*2 = 3418, B = 1968850, arrivals 75/83. -/
theorem cell0_arrivals :
    iter 75 1968850 = 1 ∧ iter 83 17719649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1968850 ↔ P 17719649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 82, value 2. -/
theorem cell0_meet : iter 82 1968850 = iter 82 17719649 := by
  decide +kernel
/-- Cell 1 at j = 1709: u = 1 + 1709*4 = 6837, B = 3938194, arrivals 168/160. -/
theorem cell1_arrivals :
    iter 168 3938194 = 1 ∧ iter 160 35443745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3938194 ↔ P 35443745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 167, value 2. -/
theorem cell1_meet : iter 167 3938194 = iter 167 35443745 := by
  decide +kernel
/-- Cell 2 at j = 1709: u = 7 + 1709*8 = 13679, B = 7879186, arrivals 85/180. -/
theorem cell2_arrivals :
    iter 85 7879186 = 1 ∧ iter 180 70912673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7879186 ↔ P 70912673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7879186 ≠ iter k 70912673 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1709: u = 11 + 1709*16 = 27355, B = 15756562, arrivals 100/100. -/
theorem cell3_arrivals :
    iter 100 15756562 = 1 ∧ iter 100 141809057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15756562 ↔ P 141809057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 56, value 135065. -/
theorem cell3_meet : iter 56 15756562 = iter 56 141809057 := by
  decide +kernel
/-- Cell 4 at j = 1709: u = 19 + 1709*32 = 54707, B = 31511314, arrivals 125/87. -/
theorem cell4_arrivals :
    iter 125 31511314 = 1 ∧ iter 87 283601825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31511314 ↔ P 283601825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 124, value 2. -/
theorem cell4_meet : iter 124 31511314 = iter 124 283601825 := by
  decide +kernel
/-- Cell 5 at j = 1709: u = 3 + 1709*64 = 109379, B = 63002386, arrivals 102/118. -/
theorem cell5_arrivals :
    iter 102 63002386 = 1 ∧ iter 118 567021473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63002386 ↔ P 567021473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 117, value 2. -/
theorem cell5_meet : iter 117 63002386 = iter 117 567021473 := by
  decide +kernel
/-- Cell 6 at j = 1709: u = 99 + 1709*128 = 218851, B = 126058258, arrivals 173/165. -/
theorem cell6_arrivals :
    iter 173 126058258 = 1 ∧ iter 165 1134524321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126058258 ↔ P 1134524321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 172, value 2. -/
theorem cell6_meet : iter 172 126058258 = iter 172 1134524321 := by
  decide +kernel
/-- Cell 7 at j = 1709: u = 35 + 1709*256 = 437539, B = 252022546, arrivals 136/109. -/
theorem cell7_arrivals :
    iter 136 252022546 = 1 ∧ iter 109 2268202913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252022546 ↔ P 2268202913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 252022546 ≠ iter k 2268202913 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1709: u = 419 + 1709*512 = 875427, B = 504246034, arrivals 175/137. -/
theorem cell8_arrivals :
    iter 175 504246034 = 1 ∧ iter 137 4538214305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504246034 ↔ P 4538214305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 174, value 2. -/
theorem cell8_meet : iter 174 504246034 = iter 174 4538214305 := by
  decide +kernel
/-- Cell 9 at j = 1709: u = 675 + 1709*1024 = 1750691, B = 1008398098, arrivals 106/130. -/
theorem cell9_arrivals :
    iter 106 1008398098 = 1 ∧ iter 130 9075582881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1008398098 ↔ P 9075582881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 129, value 2. -/
theorem cell9_meet : iter 129 1008398098 = iter 129 9075582881 := by
  decide +kernel
/-- Cell 10 at j = 1709: u = 163 + 1709*2048 = 3500195, B = 2016112402, arrivals 139/150. -/
theorem cell10_arrivals :
    iter 139 2016112402 = 1 ∧ iter 150 18145011617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2016112402 ↔ P 18145011617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2016112402 ≠ iter k 18145011617 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1709: u = 1187 + 1709*4096 = 7001251, B = 4032720658, arrivals 208/124. -/
theorem cell11_arrivals :
    iter 208 4032720658 = 1 ∧ iter 124 36294485921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4032720658 ↔ P 36294485921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 207, value 2. -/
theorem cell11_meet : iter 207 4032720658 = iter 207 36294485921 := by
  decide +kernel
/-- Cell 12 at j = 1709: u = 7331 + 1709*8192 = 14007459, B = 8068296466, arrivals 125/179. -/
theorem cell12_arrivals :
    iter 125 8068296466 = 1 ∧ iter 179 72614668193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8068296466 ↔ P 72614668193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 178, value 2. -/
theorem cell12_meet : iter 178 8068296466 = iter 178 72614668193 := by
  decide +kernel
/-- Cell 13 at j = 1709: u = 3235 + 1709*16384 = 28003491, B = 16130010898, arrivals 115/142. -/
theorem cell13_arrivals :
    iter 115 16130010898 = 1 ∧ iter 142 145170098081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16130010898 ↔ P 145170098081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16130010898 ≠ iter k 145170098081 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1709: u = 11427 + 1709*32768 = 56011939, B = 32262876946, arrivals 211/211. -/
theorem cell14_arrivals :
    iter 211 32262876946 = 1 ∧ iter 211 290365892513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32262876946 ↔ P 290365892513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 57, value 5121398. -/
theorem cell14_meet : iter 57 32262876946 = iter 57 290365892513 := by
  decide +kernel
/-- Cell 16 at j = 1709: u = 27811 + 1709*131072 = 224029859, B = 129041198866, arrivals 91/113. -/
theorem cell16_arrivals :
    iter 91 129041198866 = 1 ∧ iter 113 1161370789793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129041198866 ↔ P 1161370789793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 112, value 2. -/
theorem cell16_meet : iter 112 129041198866 = iter 112 1161370789793 := by
  decide +kernel
/-- Cell 17 at j = 1709: u = 224419 + 1709*262144 = 448228515, B = 258179624722, arrivals 325/222. -/
theorem cell17_arrivals :
    iter 325 258179624722 = 1 ∧ iter 222 2323616622497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258179624722 ↔ P 2323616622497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 258179624722 ≠ iter k 2323616622497 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1709: u = 93347 + 1709*524288 = 896101539, B = 516154486546, arrivals 101/223. -/
theorem cell18_arrivals :
    iter 101 516154486546 = 1 ∧ iter 223 4645390378913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516154486546 ↔ P 4645390378913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 222, value 2. -/
theorem cell18_meet : iter 222 516154486546 = iter 222 4645390378913 := by
  decide +kernel
/-- Cell 28 at j = 1709: u = 409824419 + 1709*452984832 = 774560902307, B = 446147079728914, arrivals 204/228. -/
theorem cell28_arrivals :
    iter 204 446147079728914 = 1 ∧ iter 228 4015323717560225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446147079728914 ↔ P 4015323717560225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 227, value 2. -/
theorem cell28_meet : iter 227 446147079728914 = iter 227 4015323717560225 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1709: [2, 7, 10, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7879186 ≠ iter k 70912673 ∧
    iter k 252022546 ≠ iter k 2268202913 ∧
    iter k 2016112402 ≠ iter k 18145011617 ∧
    iter k 16130010898 ≠ iter k 145170098081 ∧
    iter k 258179624722 ≠ iter k 2323616622497 :=
  ⟨cell2_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1709

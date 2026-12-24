set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1665.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1665, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1665 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1665.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1665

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










/-- Cell 0 at j = 1665: u = 0 + 1665*2 = 3330, B = 1918162, arrivals 75/159. -/
theorem cell0_arrivals :
    iter 75 1918162 = 1 ∧ iter 159 17263457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1918162 ↔ P 17263457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 158, value 2. -/
theorem cell0_meet : iter 158 1918162 = iter 158 17263457 := by
  decide +kernel
/-- Cell 1 at j = 1665: u = 1 + 1665*4 = 6661, B = 3836818, arrivals 52/136. -/
theorem cell1_arrivals :
    iter 52 3836818 = 1 ∧ iter 136 34531361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3836818 ↔ P 34531361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 135, value 2. -/
theorem cell1_meet : iter 135 3836818 = iter 135 34531361 := by
  decide +kernel
/-- Cell 2 at j = 1665: u = 7 + 1665*8 = 13327, B = 7676434, arrivals 180/123. -/
theorem cell2_arrivals :
    iter 180 7676434 = 1 ∧ iter 123 69087905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7676434 ↔ P 69087905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7676434 ≠ iter k 69087905 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1665: u = 11 + 1665*16 = 26651, B = 15351058, arrivals 181/116. -/
theorem cell3_arrivals :
    iter 181 15351058 = 1 ∧ iter 116 138159521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15351058 ↔ P 138159521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15351058 ≠ iter k 138159521 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1665: u = 19 + 1665*32 = 53299, B = 30700306, arrivals 87/155. -/
theorem cell4_arrivals :
    iter 87 30700306 = 1 ∧ iter 155 276302753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30700306 ↔ P 276302753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 154, value 2. -/
theorem cell4_meet : iter 154 30700306 = iter 154 276302753 := by
  decide +kernel
/-- Cell 5 at j = 1665: u = 3 + 1665*64 = 106563, B = 61380370, arrivals 164/164. -/
theorem cell5_arrivals :
    iter 164 61380370 = 1 ∧ iter 164 552423329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61380370 ↔ P 552423329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 54, value 701534. -/
theorem cell5_meet : iter 54 61380370 = iter 54 552423329 := by
  decide +kernel
/-- Cell 6 at j = 1665: u = 99 + 1665*128 = 213219, B = 122814226, arrivals 146/138. -/
theorem cell6_arrivals :
    iter 146 122814226 = 1 ∧ iter 138 1105328033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122814226 ↔ P 1105328033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 145, value 2. -/
theorem cell6_meet : iter 145 122814226 = iter 145 1105328033 := by
  decide +kernel
/-- Cell 7 at j = 1665: u = 35 + 1665*256 = 426275, B = 245534482, arrivals 185/185. -/
theorem cell7_arrivals :
    iter 185 245534482 = 1 ∧ iter 185 2209810337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245534482 ↔ P 2209810337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 36871760. -/
theorem cell7_meet : iter 17 245534482 = iter 17 2209810337 := by
  decide +kernel
/-- Cell 8 at j = 1665: u = 419 + 1665*512 = 852899, B = 491269906, arrivals 205/205. -/
theorem cell8_arrivals :
    iter 205 491269906 = 1 ∧ iter 205 4421429153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491269906 ↔ P 4421429153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 58, value 9475058. -/
theorem cell8_meet : iter 58 491269906 = iter 58 4421429153 := by
  decide +kernel
/-- Cell 9 at j = 1665: u = 675 + 1665*1024 = 1705635, B = 982445842, arrivals 187/141. -/
theorem cell9_arrivals :
    iter 187 982445842 = 1 ∧ iter 141 8842012577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 982445842 ↔ P 8842012577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 186, value 2. -/
theorem cell9_meet : iter 186 982445842 = iter 186 8842012577 := by
  decide +kernel
/-- Cell 10 at j = 1665: u = 163 + 1665*2048 = 3410083, B = 1964207890, arrivals 85/188. -/
theorem cell10_arrivals :
    iter 85 1964207890 = 1 ∧ iter 188 17677871009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1964207890 ↔ P 17677871009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1964207890 ≠ iter k 17677871009 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1665: u = 1187 + 1665*4096 = 6821027, B = 3928911634, arrivals 146/170. -/
theorem cell11_arrivals :
    iter 146 3928911634 = 1 ∧ iter 170 35360204705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3928911634 ↔ P 35360204705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 169, value 2. -/
theorem cell11_meet : iter 169 3928911634 = iter 169 35360204705 := by
  decide +kernel
/-- Cell 12 at j = 1665: u = 7331 + 1665*8192 = 13647011, B = 7860678418, arrivals 133/190. -/
theorem cell12_arrivals :
    iter 133 7860678418 = 1 ∧ iter 190 70746105761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7860678418 ↔ P 70746105761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7860678418 ≠ iter k 70746105761 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1665: u = 3235 + 1665*16384 = 27282595, B = 15714774802, arrivals 164/221. -/
theorem cell13_arrivals :
    iter 164 15714774802 = 1 ∧ iter 221 141432973217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15714774802 ↔ P 141432973217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15714774802 ≠ iter k 141432973217 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1665: u = 11427 + 1665*32768 = 54570147, B = 31432404754, arrivals 149/165. -/
theorem cell14_arrivals :
    iter 149 31432404754 = 1 ∧ iter 165 282891642785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31432404754 ↔ P 282891642785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 164, value 2. -/
theorem cell14_meet : iter 164 31432404754 = iter 164 282891642785 := by
  decide +kernel
/-- Cell 16 at j = 1665: u = 27811 + 1665*131072 = 218262691, B = 125719310098, arrivals 286/167. -/
theorem cell16_arrivals :
    iter 286 125719310098 = 1 ∧ iter 167 1131473790881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125719310098 ↔ P 1131473790881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 125719310098 ≠ iter k 1131473790881 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1665: u = 224419 + 1665*262144 = 436694179, B = 251535847186, arrivals 157/138. -/
theorem cell17_arrivals :
    iter 157 251535847186 = 1 ∧ iter 138 2263822624673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251535847186 ↔ P 2263822624673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 251535847186 ≠ iter k 2263822624673 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1665: u = 93347 + 1665*524288 = 873032867, B = 502866931474, arrivals 104/215. -/
theorem cell18_arrivals :
    iter 104 502866931474 = 1 ∧ iter 215 4525802383265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502866931474 ↔ P 4525802383265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 502866931474 ≠ iter k 4525802383265 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1665: u = 409824419 + 1665*452984832 = 754629569699, B = 434666632146706, arrivals 258/247. -/
theorem cell28_arrivals :
    iter 258 434666632146706 = 1 ∧ iter 247 3911999689320353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434666632146706 ↔ P 3911999689320353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 434666632146706 ≠ iter k 3911999689320353 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1665: [2, 3, 10, 12, 13, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7676434 ≠ iter k 69087905 ∧
    iter k 15351058 ≠ iter k 138159521 ∧
    iter k 1964207890 ≠ iter k 17677871009 ∧
    iter k 7860678418 ≠ iter k 70746105761 ∧
    iter k 15714774802 ≠ iter k 141432973217 ∧
    iter k 125719310098 ≠ iter k 1131473790881 ∧
    iter k 251535847186 ≠ iter k 2263822624673 ∧
    iter k 502866931474 ≠ iter k 4525802383265 ∧
    iter k 434666632146706 ≠ iter k 3911999689320353 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1665

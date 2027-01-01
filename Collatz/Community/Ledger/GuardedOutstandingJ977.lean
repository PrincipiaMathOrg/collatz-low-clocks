set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 977.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 977, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 977 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 977.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ977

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










/-- Cell 0 at j = 977: u = 0 + 977*2 = 1954, B = 1125586, arrivals 60/163. -/
theorem cell0_arrivals :
    iter 60 1125586 = 1 ∧ iter 163 10130273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1125586 ↔ P 10130273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1125586 ≠ iter k 10130273 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 977: u = 1 + 977*4 = 3909, B = 2251666, arrivals 61/164. -/
theorem cell1_arrivals :
    iter 61 2251666 = 1 ∧ iter 164 20264993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2251666 ↔ P 20264993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2251666 ≠ iter k 20264993 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 977: u = 7 + 977*8 = 7823, B = 4506130, arrivals 130/165. -/
theorem cell2_arrivals :
    iter 130 4506130 = 1 ∧ iter 165 40555169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4506130 ↔ P 40555169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4506130 ≠ iter k 40555169 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 977: u = 11 + 977*16 = 15643, B = 9010450, arrivals 109/185. -/
theorem cell3_arrivals :
    iter 109 9010450 = 1 ∧ iter 185 81094049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9010450 ↔ P 81094049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 184, value 2. -/
theorem cell3_meet : iter 184 9010450 = iter 184 81094049 := by
  decide +kernel
/-- Cell 4 at j = 977: u = 19 + 977*32 = 31283, B = 18019090, arrivals 78/78. -/
theorem cell4_arrivals :
    iter 78 18019090 = 1 ∧ iter 78 162171809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18019090 ↔ P 162171809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 33, value 812693. -/
theorem cell4_meet : iter 33 18019090 = iter 33 162171809 := by
  decide +kernel
/-- Cell 5 at j = 977: u = 3 + 977*64 = 62531, B = 36017938, arrivals 271/95. -/
theorem cell5_arrivals :
    iter 271 36017938 = 1 ∧ iter 95 324161441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36017938 ↔ P 324161441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 270, value 2. -/
theorem cell5_meet : iter 270 36017938 = iter 270 324161441 := by
  decide +kernel
/-- Cell 6 at j = 977: u = 99 + 977*128 = 125155, B = 72089362, arrivals 131/131. -/
theorem cell6_arrivals :
    iter 131 72089362 = 1 ∧ iter 131 648804257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72089362 ↔ P 648804257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 13701170. -/
theorem cell6_meet : iter 23 72089362 = iter 23 648804257 := by
  decide +kernel
/-- Cell 7 at j = 977: u = 35 + 977*256 = 250147, B = 144084754, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 144084754 = 1 ∧ iter 135 1296762785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144084754 ↔ P 1296762785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 21637118. -/
theorem cell7_meet : iter 17 144084754 = iter 17 1296762785 := by
  decide +kernel
/-- Cell 8 at j = 977: u = 419 + 977*512 = 500643, B = 288370450, arrivals 171/209. -/
theorem cell8_arrivals :
    iter 171 288370450 = 1 ∧ iter 209 2595334049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288370450 ↔ P 2595334049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 208, value 2. -/
theorem cell8_meet : iter 208 288370450 = iter 208 2595334049 := by
  decide +kernel
/-- Cell 9 at j = 977: u = 675 + 977*1024 = 1001123, B = 576646930, arrivals 172/172. -/
theorem cell9_arrivals :
    iter 172 576646930 = 1 ∧ iter 172 5189822369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576646930 ↔ P 5189822369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 3424889. -/
theorem cell9_meet : iter 28 576646930 = iter 28 5189822369 := by
  decide +kernel
/-- Cell 10 at j = 977: u = 163 + 977*2048 = 2001059, B = 1152610066, arrivals 200/138. -/
theorem cell10_arrivals :
    iter 200 1152610066 = 1 ∧ iter 138 10373490593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1152610066 ↔ P 10373490593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 199, value 2. -/
theorem cell10_meet : iter 199 1152610066 = iter 199 10373490593 := by
  decide +kernel
/-- Cell 11 at j = 977: u = 1187 + 977*4096 = 4002979, B = 2305715986, arrivals 139/139. -/
theorem cell11_arrivals :
    iter 139 2305715986 = 1 ∧ iter 139 20751443873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2305715986 ↔ P 20751443873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 122, value 497. -/
theorem cell11_meet : iter 122 2305715986 = iter 122 20751443873 := by
  decide +kernel
/-- Cell 12 at j = 977: u = 7331 + 977*8192 = 8010915, B = 4614287122, arrivals 175/183. -/
theorem cell12_arrivals :
    iter 175 4614287122 = 1 ∧ iter 183 41528584097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4614287122 ↔ P 41528584097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 182, value 2. -/
theorem cell12_meet : iter 182 4614287122 = iter 182 41528584097 := by
  decide +kernel
/-- Cell 13 at j = 977: u = 3235 + 977*16384 = 16010403, B = 9221992210, arrivals 203/187. -/
theorem cell13_arrivals :
    iter 203 9221992210 = 1 ∧ iter 187 82997929889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9221992210 ↔ P 82997929889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 202, value 2. -/
theorem cell13_meet : iter 202 9221992210 = iter 202 82997929889 := by
  decide +kernel
/-- Cell 14 at j = 977: u = 11427 + 977*32768 = 32025763, B = 18446839570, arrivals 204/204. -/
theorem cell14_arrivals :
    iter 204 18446839570 = 1 ∧ iter 204 166021556129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18446839570 ↔ P 166021556129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 149, value 3827. -/
theorem cell14_meet : iter 149 18446839570 = iter 149 166021556129 := by
  decide +kernel
/-- Cell 16 at j = 977: u = 27811 + 977*131072 = 128085155, B = 73777049362, arrivals 144/144. -/
theorem cell16_arrivals :
    iter 144 73777049362 = 1 ∧ iter 144 663993444257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73777049362 ↔ P 663993444257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 311950217. -/
theorem cell16_meet : iter 38 73777049362 = iter 38 663993444257 := by
  decide +kernel
/-- Cell 17 at j = 977: u = 224419 + 977*262144 = 256339107, B = 147651325714, arrivals 142/126. -/
theorem cell17_arrivals :
    iter 142 147651325714 = 1 ∧ iter 126 1328861931425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147651325714 ↔ P 1328861931425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 141, value 2. -/
theorem cell17_meet : iter 141 147651325714 = iter 141 1328861931425 := by
  decide +kernel
/-- Cell 18 at j = 977: u = 93347 + 977*524288 = 512322723, B = 295097888530, arrivals 208/124. -/
theorem cell18_arrivals :
    iter 208 295097888530 = 1 ∧ iter 124 2655880996769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295097888530 ↔ P 2655880996769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 207, value 2. -/
theorem cell18_meet : iter 207 295097888530 = iter 207 2655880996769 := by
  decide +kernel
/-- Cell 28 at j = 977: u = 409824419 + 977*452984832 = 442976005283, B = 255154179043090, arrivals 148/289. -/
theorem cell28_arrivals :
    iter 148 255154179043090 = 1 ∧ iter 289 2296387611387809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255154179043090 ↔ P 2296387611387809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 255154179043090 ≠ iter k 2296387611387809 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 977: [0, 1, 2, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1125586 ≠ iter k 10130273 ∧
    iter k 2251666 ≠ iter k 20264993 ∧
    iter k 4506130 ≠ iter k 40555169 ∧
    iter k 255154179043090 ≠ iter k 2296387611387809 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ977

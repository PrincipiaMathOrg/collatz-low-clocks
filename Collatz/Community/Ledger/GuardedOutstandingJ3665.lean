set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3665.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3665, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3665 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3665.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3665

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










/-- Cell 0 at j = 3665: u = 0 + 3665*2 = 7330, B = 4222162, arrivals 87/87. -/
theorem cell0_arrivals :
    iter 87 4222162 = 1 ∧ iter 87 37999457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4222162 ↔ P 37999457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 58, value 3017. -/
theorem cell0_meet : iter 58 4222162 = iter 58 37999457 := by
  decide +kernel
/-- Cell 1 at j = 3665: u = 1 + 3665*4 = 14661, B = 8444818, arrivals 93/120. -/
theorem cell1_arrivals :
    iter 93 8444818 = 1 ∧ iter 120 76003361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8444818 ↔ P 76003361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8444818 ≠ iter k 76003361 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3665: u = 7 + 3665*8 = 29327, B = 16892434, arrivals 105/105. -/
theorem cell2_arrivals :
    iter 105 16892434 = 1 ∧ iter 105 152031905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16892434 ↔ P 152031905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 38, value 642836. -/
theorem cell2_meet : iter 38 16892434 = iter 38 152031905 := by
  decide +kernel
/-- Cell 3 at j = 3665: u = 11 + 3665*16 = 58651, B = 33783058, arrivals 179/179. -/
theorem cell3_arrivals :
    iter 179 33783058 = 1 ∧ iter 179 304047521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33783058 ↔ P 304047521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 34, value 253946. -/
theorem cell3_meet : iter 34 33783058 = iter 34 304047521 := by
  decide +kernel
/-- Cell 4 at j = 3665: u = 19 + 3665*32 = 117299, B = 67564306, arrivals 207/123. -/
theorem cell4_arrivals :
    iter 207 67564306 = 1 ∧ iter 123 608078753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67564306 ↔ P 608078753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 206, value 2. -/
theorem cell4_meet : iter 206 67564306 = iter 206 608078753 := by
  decide +kernel
/-- Cell 5 at j = 3665: u = 3 + 3665*64 = 234563, B = 135108370, arrivals 189/154. -/
theorem cell5_arrivals :
    iter 189 135108370 = 1 ∧ iter 154 1215975329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135108370 ↔ P 1215975329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 135108370 ≠ iter k 1215975329 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3665: u = 99 + 3665*128 = 469219, B = 270270226, arrivals 182/117. -/
theorem cell6_arrivals :
    iter 182 270270226 = 1 ∧ iter 117 2432432033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270270226 ↔ P 2432432033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 270270226 ≠ iter k 2432432033 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3665: u = 35 + 3665*256 = 938275, B = 540446482, arrivals 202/202. -/
theorem cell7_arrivals :
    iter 202 540446482 = 1 ∧ iter 202 4864018337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540446482 ↔ P 4864018337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 81158510. -/
theorem cell7_meet : iter 17 540446482 = iter 17 4864018337 := by
  decide +kernel
/-- Cell 8 at j = 3665: u = 419 + 3665*512 = 1876899, B = 1081093906, arrivals 95/203. -/
theorem cell8_arrivals :
    iter 95 1081093906 = 1 ∧ iter 203 9729845153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1081093906 ↔ P 9729845153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 202, value 2. -/
theorem cell8_meet : iter 202 1081093906 = iter 202 9729845153 := by
  decide +kernel
/-- Cell 9 at j = 3665: u = 675 + 3665*1024 = 3753635, B = 2162093842, arrivals 128/96. -/
theorem cell9_arrivals :
    iter 128 2162093842 = 1 ∧ iter 96 19458844577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2162093842 ↔ P 19458844577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 127, value 2. -/
theorem cell9_meet : iter 127 2162093842 = iter 127 19458844577 := by
  decide +kernel
/-- Cell 10 at j = 3665: u = 163 + 3665*2048 = 7506083, B = 4323503890, arrivals 97/159. -/
theorem cell10_arrivals :
    iter 97 4323503890 = 1 ∧ iter 159 38911535009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4323503890 ↔ P 38911535009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 4323503890 = iter 158 38911535009 := by
  decide +kernel
/-- Cell 11 at j = 3665: u = 1187 + 3665*4096 = 15013027, B = 8647503634, arrivals 187/225. -/
theorem cell11_arrivals :
    iter 187 8647503634 = 1 ∧ iter 225 77827532705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8647503634 ↔ P 77827532705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 224, value 2. -/
theorem cell11_meet : iter 224 8647503634 = iter 224 77827532705 := by
  decide +kernel
/-- Cell 12 at j = 3665: u = 7331 + 3665*8192 = 30031011, B = 17297862418, arrivals 131/196. -/
theorem cell12_arrivals :
    iter 131 17297862418 = 1 ∧ iter 196 155680761761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17297862418 ↔ P 155680761761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17297862418 ≠ iter k 155680761761 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3665: u = 3235 + 3665*16384 = 60050595, B = 34589142802, arrivals 105/197. -/
theorem cell13_arrivals :
    iter 105 34589142802 = 1 ∧ iter 197 311302285217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34589142802 ↔ P 311302285217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 196, value 2. -/
theorem cell13_meet : iter 196 34589142802 = iter 196 311302285217 := by
  decide +kernel
/-- Cell 14 at j = 3665: u = 11427 + 3665*32768 = 120106147, B = 69181140754, arrivals 228/228. -/
theorem cell14_arrivals :
    iter 228 69181140754 = 1 ∧ iter 228 622630266785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69181140754 ↔ P 622630266785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 37, value 65003870. -/
theorem cell14_meet : iter 37 69181140754 = iter 37 622630266785 := by
  decide +kernel
/-- Cell 16 at j = 3665: u = 27811 + 3665*131072 = 480406691, B = 276714254098, arrivals 211/211. -/
theorem cell16_arrivals :
    iter 211 276714254098 = 1 ∧ iter 211 2490428286881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276714254098 ↔ P 2490428286881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 142, value 125. -/
theorem cell16_meet : iter 142 276714254098 = iter 142 2490428286881 := by
  decide +kernel
/-- Cell 17 at j = 3665: u = 224419 + 3665*262144 = 960982179, B = 553525735186, arrivals 174/212. -/
theorem cell17_arrivals :
    iter 174 553525735186 = 1 ∧ iter 212 4981731616673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553525735186 ↔ P 4981731616673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 211, value 2. -/
theorem cell17_meet : iter 211 553525735186 = iter 211 4981731616673 := by
  decide +kernel
/-- Cell 18 at j = 3665: u = 93347 + 3665*524288 = 1921608867, B = 1106846707474, arrivals 240/221. -/
theorem cell18_arrivals :
    iter 240 1106846707474 = 1 ∧ iter 221 9961620367265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1106846707474 ↔ P 9961620367265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1106846707474 ≠ iter k 9961620367265 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3665: u = 409824419 + 3665*452984832 = 1660599233699, B = 956505158610706, arrivals 340/207. -/
theorem cell28_arrivals :
    iter 340 956505158610706 = 1 ∧ iter 207 8608546427496353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 956505158610706 ↔ P 8608546427496353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 956505158610706 ≠ iter k 8608546427496353 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3665: [1, 5, 6, 12, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8444818 ≠ iter k 76003361 ∧
    iter k 135108370 ≠ iter k 1215975329 ∧
    iter k 270270226 ≠ iter k 2432432033 ∧
    iter k 17297862418 ≠ iter k 155680761761 ∧
    iter k 1106846707474 ≠ iter k 9961620367265 ∧
    iter k 956505158610706 ≠ iter k 8608546427496353 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3665

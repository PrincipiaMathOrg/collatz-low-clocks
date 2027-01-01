set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3760.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3760, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3760 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3760.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3760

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










/-- Cell 0 at j = 3760: u = 0 + 3760*2 = 7520, B = 4331602, arrivals 111/100. -/
theorem cell0_arrivals :
    iter 111 4331602 = 1 ∧ iter 100 38984417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4331602 ↔ P 38984417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4331602 ≠ iter k 38984417 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3760: u = 1 + 3760*4 = 15041, B = 8663698, arrivals 74/104. -/
theorem cell1_arrivals :
    iter 74 8663698 = 1 ∧ iter 104 77973281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8663698 ↔ P 77973281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 103, value 2. -/
theorem cell1_meet : iter 103 8663698 = iter 103 77973281 := by
  decide +kernel
/-- Cell 2 at j = 3760: u = 7 + 3760*8 = 30087, B = 17330194, arrivals 75/178. -/
theorem cell2_arrivals :
    iter 75 17330194 = 1 ∧ iter 178 155971745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17330194 ↔ P 155971745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17330194 ≠ iter k 155971745 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3760: u = 11 + 3760*16 = 60171, B = 34658578, arrivals 168/84. -/
theorem cell3_arrivals :
    iter 168 34658578 = 1 ∧ iter 84 311927201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34658578 ↔ P 311927201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 167, value 2. -/
theorem cell3_meet : iter 167 34658578 = iter 167 311927201 := by
  decide +kernel
/-- Cell 4 at j = 3760: u = 19 + 3760*32 = 120339, B = 69315346, arrivals 169/169. -/
theorem cell4_arrivals :
    iter 169 69315346 = 1 ∧ iter 169 623838113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69315346 ↔ P 623838113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 39, value 16283. -/
theorem cell4_meet : iter 39 69315346 = iter 39 623838113 := by
  decide +kernel
/-- Cell 5 at j = 3760: u = 3 + 3760*64 = 240643, B = 138610450, arrivals 116/105. -/
theorem cell5_arrivals :
    iter 116 138610450 = 1 ∧ iter 105 1247494049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138610450 ↔ P 1247494049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 138610450 ≠ iter k 1247494049 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3760: u = 99 + 3760*128 = 481379, B = 277274386, arrivals 109/125. -/
theorem cell6_arrivals :
    iter 109 277274386 = 1 ∧ iter 125 2495469473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277274386 ↔ P 2495469473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 124, value 2. -/
theorem cell6_meet : iter 124 277274386 = iter 124 2495469473 := by
  decide +kernel
/-- Cell 7 at j = 3760: u = 35 + 3760*256 = 962595, B = 554454802, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 554454802 = 1 ∧ iter 110 4990093217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554454802 ↔ P 4990093217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 55508087. -/
theorem cell7_meet : iter 16 554454802 = iter 16 4990093217 := by
  decide +kernel
/-- Cell 8 at j = 3760: u = 419 + 3760*512 = 1925539, B = 1109110546, arrivals 249/249. -/
theorem cell8_arrivals :
    iter 249 1109110546 = 1 ∧ iter 249 9981994913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1109110546 ↔ P 9981994913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 83277218. -/
theorem cell8_meet : iter 18 1109110546 = iter 18 9981994913 := by
  decide +kernel
/-- Cell 9 at j = 3760: u = 675 + 3760*1024 = 3850915, B = 2218127122, arrivals 166/90. -/
theorem cell9_arrivals :
    iter 166 2218127122 = 1 ∧ iter 90 19963144097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2218127122 ↔ P 19963144097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 165, value 2. -/
theorem cell9_meet : iter 165 2218127122 = iter 165 19963144097 := by
  decide +kernel
/-- Cell 10 at j = 3760: u = 163 + 3760*2048 = 7700643, B = 4435570450, arrivals 113/251. -/
theorem cell10_arrivals :
    iter 113 4435570450 = 1 ∧ iter 251 39920134049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4435570450 ↔ P 39920134049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 250, value 2. -/
theorem cell10_meet : iter 250 4435570450 = iter 250 39920134049 := by
  decide +kernel
/-- Cell 11 at j = 3760: u = 1187 + 3760*4096 = 15402147, B = 8871636754, arrivals 114/130. -/
theorem cell11_arrivals :
    iter 114 8871636754 = 1 ∧ iter 130 79844730785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8871636754 ↔ P 79844730785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 129, value 2. -/
theorem cell11_meet : iter 129 8871636754 = iter 129 79844730785 := by
  decide +kernel
/-- Cell 12 at j = 3760: u = 7331 + 3760*8192 = 30809251, B = 17746128658, arrivals 188/242. -/
theorem cell12_arrivals :
    iter 188 17746128658 = 1 ∧ iter 242 159715157921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17746128658 ↔ P 159715157921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 241, value 2. -/
theorem cell12_meet : iter 241 17746128658 = iter 241 159715157921 := by
  decide +kernel
/-- Cell 13 at j = 3760: u = 3235 + 3760*16384 = 61607075, B = 35485675282, arrivals 146/146. -/
theorem cell13_arrivals :
    iter 146 35485675282 = 1 ∧ iter 146 319371077537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35485675282 ↔ P 319371077537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 107, value 38153. -/
theorem cell13_meet : iter 107 35485675282 = iter 107 319371077537 := by
  decide +kernel
/-- Cell 14 at j = 3760: u = 11427 + 3760*32768 = 123219107, B = 70974205714, arrivals 163/163. -/
theorem cell14_arrivals :
    iter 163 70974205714 = 1 ∧ iter 163 638767851425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70974205714 ↔ P 638767851425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 31, value 158076839. -/
theorem cell14_meet : iter 31 70974205714 = iter 31 638767851425 := by
  decide +kernel
/-- Cell 16 at j = 3760: u = 27811 + 3760*131072 = 492858531, B = 283886513938, arrivals 119/149. -/
theorem cell16_arrivals :
    iter 119 283886513938 = 1 ∧ iter 149 2554978625441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283886513938 ↔ P 2554978625441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 148, value 2. -/
theorem cell16_meet : iter 148 283886513938 = iter 148 2554978625441 := by
  decide +kernel
/-- Cell 17 at j = 3760: u = 224419 + 3760*262144 = 985885859, B = 567870254866, arrivals 193/193. -/
theorem cell17_arrivals :
    iter 193 567870254866 = 1 ∧ iter 193 5110832293793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567870254866 ↔ P 5110832293793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 51, value 641020574. -/
theorem cell17_meet : iter 51 567870254866 = iter 51 5110832293793 := by
  decide +kernel
/-- Cell 18 at j = 3760: u = 93347 + 3760*524288 = 1971416227, B = 1135535746834, arrivals 167/167. -/
theorem cell18_arrivals :
    iter 167 1135535746834 = 1 ∧ iter 167 10219821721505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1135535746834 ↔ P 10219821721505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 82, value 951635. -/
theorem cell18_meet : iter 82 1135535746834 = iter 82 10219821721505 := by
  decide +kernel
/-- Cell 28 at j = 3760: u = 409824419 + 3760*452984832 = 1703632792739, B = 981292488617746, arrivals 226/156. -/
theorem cell28_arrivals :
    iter 226 981292488617746 = 1 ∧ iter 156 8831632397559713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 981292488617746 ↔ P 8831632397559713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 225, value 2. -/
theorem cell28_meet : iter 225 981292488617746 = iter 225 8831632397559713 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3760: [0, 2, 5]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4331602 ≠ iter k 38984417 ∧
    iter k 17330194 ≠ iter k 155971745 ∧
    iter k 138610450 ≠ iter k 1247494049 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k⟩

end GuardedOutstandingJ3760

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2646.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2646, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2646 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2646.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2646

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










/-- Cell 0 at j = 2646: u = 0 + 2646*2 = 5292, B = 3048274, arrivals 231/147. -/
theorem cell0_arrivals :
    iter 231 3048274 = 1 ∧ iter 147 27434465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3048274 ↔ P 27434465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 230, value 2. -/
theorem cell0_meet : iter 230 3048274 = iter 230 27434465 := by
  decide +kernel
/-- Cell 1 at j = 2646: u = 1 + 2646*4 = 10585, B = 6097042, arrivals 91/91. -/
theorem cell1_arrivals :
    iter 91 6097042 = 1 ∧ iter 91 54873377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6097042 ↔ P 54873377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 17, value 915590. -/
theorem cell1_meet : iter 17 6097042 = iter 17 54873377 := by
  decide +kernel
/-- Cell 2 at j = 2646: u = 7 + 2646*8 = 21175, B = 12196882, arrivals 76/157. -/
theorem cell2_arrivals :
    iter 76 12196882 = 1 ∧ iter 157 109771937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12196882 ↔ P 109771937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12196882 ≠ iter k 109771937 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2646: u = 11 + 2646*16 = 42347, B = 24391954, arrivals 150/161. -/
theorem cell3_arrivals :
    iter 150 24391954 = 1 ∧ iter 161 219527585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24391954 ↔ P 219527585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24391954 ≠ iter k 219527585 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2646: u = 19 + 2646*32 = 84691, B = 48782098, arrivals 151/124. -/
theorem cell4_arrivals :
    iter 151 48782098 = 1 ∧ iter 124 439038881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48782098 ↔ P 439038881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 48782098 ≠ iter k 439038881 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2646: u = 3 + 2646*64 = 169347, B = 97543954, arrivals 236/95. -/
theorem cell5_arrivals :
    iter 236 97543954 = 1 ∧ iter 95 877895585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97543954 ↔ P 877895585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 97543954 ≠ iter k 877895585 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2646: u = 99 + 2646*128 = 338787, B = 195141394, arrivals 161/134. -/
theorem cell6_arrivals :
    iter 161 195141394 = 1 ∧ iter 134 1756272545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195141394 ↔ P 1756272545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 195141394 ≠ iter k 1756272545 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2646: u = 35 + 2646*256 = 677411, B = 390188818, arrivals 100/65. -/
theorem cell7_arrivals :
    iter 100 390188818 = 1 ∧ iter 65 3511699361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390188818 ↔ P 3511699361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 390188818 ≠ iter k 3511699361 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2646: u = 419 + 2646*512 = 1355171, B = 780578578, arrivals 163/101. -/
theorem cell8_arrivals :
    iter 163 780578578 = 1 ∧ iter 101 7025207201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 780578578 ↔ P 7025207201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 162, value 2. -/
theorem cell8_meet : iter 162 780578578 = iter 162 7025207201 := by
  decide +kernel
/-- Cell 9 at j = 2646: u = 675 + 2646*1024 = 2710179, B = 1561063186, arrivals 164/164. -/
theorem cell9_arrivals :
    iter 164 1561063186 = 1 ∧ iter 164 14049568673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1561063186 ↔ P 14049568673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 47, value 9398144. -/
theorem cell9_meet : iter 47 1561063186 = iter 47 14049568673 := by
  decide +kernel
/-- Cell 10 at j = 2646: u = 163 + 2646*2048 = 5419171, B = 3121442578, arrivals 130/100. -/
theorem cell10_arrivals :
    iter 130 3121442578 = 1 ∧ iter 100 28092983201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3121442578 ↔ P 28092983201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 129, value 2. -/
theorem cell10_meet : iter 129 3121442578 = iter 129 28092983201 := by
  decide +kernel
/-- Cell 11 at j = 2646: u = 1187 + 2646*4096 = 10839203, B = 6243381010, arrivals 69/158. -/
theorem cell11_arrivals :
    iter 69 6243381010 = 1 ∧ iter 158 56190429089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6243381010 ↔ P 56190429089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6243381010 ≠ iter k 56190429089 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2646: u = 7331 + 2646*8192 = 21683363, B = 12489617170, arrivals 124/197. -/
theorem cell12_arrivals :
    iter 124 12489617170 = 1 ∧ iter 197 112406554529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12489617170 ↔ P 112406554529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12489617170 ≠ iter k 112406554529 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2646: u = 3235 + 2646*16384 = 43355299, B = 24972652306, arrivals 244/171. -/
theorem cell13_arrivals :
    iter 244 24972652306 = 1 ∧ iter 171 224753870753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24972652306 ↔ P 224753870753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24972652306 ≠ iter k 224753870753 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2646: u = 11427 + 2646*32768 = 86715555, B = 49948159762, arrivals 142/107. -/
theorem cell14_arrivals :
    iter 142 49948159762 = 1 ∧ iter 107 449533437857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49948159762 ↔ P 449533437857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 49948159762 ≠ iter k 449533437857 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2646: u = 27811 + 2646*131072 = 346844323, B = 199782330130, arrivals 74/174. -/
theorem cell16_arrivals :
    iter 74 199782330130 = 1 ∧ iter 174 1798040971169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199782330130 ↔ P 1798040971169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 173, value 2. -/
theorem cell16_meet : iter 173 199782330130 = iter 173 1798040971169 := by
  decide +kernel
/-- Cell 17 at j = 2646: u = 224419 + 2646*262144 = 693857443, B = 399661887250, arrivals 164/191. -/
theorem cell17_arrivals :
    iter 164 399661887250 = 1 ∧ iter 191 3596956985249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399661887250 ↔ P 3596956985249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 399661887250 ≠ iter k 3596956985249 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2646: u = 93347 + 2646*524288 = 1387359395, B = 799119011602, arrivals 176/146. -/
theorem cell18_arrivals :
    iter 176 799119011602 = 1 ∧ iter 146 7192071104417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 799119011602 ↔ P 7192071104417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 175, value 2. -/
theorem cell18_meet : iter 175 799119011602 = iter 175 7192071104417 := by
  decide +kernel
/-- Cell 28 at j = 2646: u = 409824419 + 2646*452984832 = 1199007689891, B = 690628429377298, arrivals 216/273. -/
theorem cell28_arrivals :
    iter 216 690628429377298 = 1 ∧ iter 273 6215655864395681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 690628429377298 ↔ P 6215655864395681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 690628429377298 ≠ iter k 6215655864395681 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 2646: [2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12196882 ≠ iter k 109771937 ∧
    iter k 24391954 ≠ iter k 219527585 ∧
    iter k 48782098 ≠ iter k 439038881 ∧
    iter k 97543954 ≠ iter k 877895585 ∧
    iter k 195141394 ≠ iter k 1756272545 ∧
    iter k 390188818 ≠ iter k 3511699361 ∧
    iter k 6243381010 ≠ iter k 56190429089 ∧
    iter k 12489617170 ≠ iter k 112406554529 ∧
    iter k 24972652306 ≠ iter k 224753870753 ∧
    iter k 49948159762 ≠ iter k 449533437857 ∧
    iter k 399661887250 ≠ iter k 3596956985249 ∧
    iter k 690628429377298 ≠ iter k 6215655864395681 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2646

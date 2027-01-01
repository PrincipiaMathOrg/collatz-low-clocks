set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 330.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 330, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 330 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 330.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ330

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










/-- Cell 0 at j = 330: u = 0 + 330*2 = 660, B = 380242, arrivals 117/117. -/
theorem cell0_arrivals :
    iter 117 380242 = 1 ∧ iter 117 3422177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380242 ↔ P 3422177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 28, value 60977. -/
theorem cell0_meet : iter 28 380242 = iter 28 3422177 := by
  decide +kernel
/-- Cell 1 at j = 330: u = 1 + 330*4 = 1321, B = 760978, arrivals 45/145. -/
theorem cell1_arrivals :
    iter 45 760978 = 1 ∧ iter 145 6848801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 760978 ↔ P 6848801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 144, value 2. -/
theorem cell1_meet : iter 144 760978 = iter 144 6848801 := by
  decide +kernel
/-- Cell 2 at j = 330: u = 7 + 330*8 = 2647, B = 1524754, arrivals 89/73. -/
theorem cell2_arrivals :
    iter 89 1524754 = 1 ∧ iter 73 13722785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1524754 ↔ P 13722785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 88, value 2. -/
theorem cell2_meet : iter 88 1524754 = iter 88 13722785 := by
  decide +kernel
/-- Cell 3 at j = 330: u = 11 + 330*16 = 5291, B = 3047698, arrivals 147/147. -/
theorem cell3_arrivals :
    iter 147 3047698 = 1 ∧ iter 147 27429281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3047698 ↔ P 27429281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 81, value 47. -/
theorem cell3_meet : iter 81 3047698 = iter 81 27429281 := by
  decide +kernel
/-- Cell 4 at j = 330: u = 19 + 330*32 = 10579, B = 6093586, arrivals 59/167. -/
theorem cell4_arrivals :
    iter 59 6093586 = 1 ∧ iter 167 54842273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6093586 ↔ P 54842273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 166, value 2. -/
theorem cell4_meet : iter 166 6093586 = iter 166 54842273 := by
  decide +kernel
/-- Cell 5 at j = 330: u = 3 + 330*64 = 21123, B = 12166930, arrivals 122/60. -/
theorem cell5_arrivals :
    iter 122 12166930 = 1 ∧ iter 60 109502369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12166930 ↔ P 109502369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 121, value 2. -/
theorem cell5_meet : iter 121 12166930 = iter 121 109502369 := by
  decide +kernel
/-- Cell 6 at j = 330: u = 99 + 330*128 = 42339, B = 24387346, arrivals 61/61. -/
theorem cell6_arrivals :
    iter 61 24387346 = 1 ∧ iter 61 219486113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24387346 ↔ P 219486113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 1545005. -/
theorem cell6_meet : iter 23 24387346 = iter 23 219486113 := by
  decide +kernel
/-- Cell 7 at j = 330: u = 35 + 330*256 = 84515, B = 48680722, arrivals 116/178. -/
theorem cell7_arrivals :
    iter 116 48680722 = 1 ∧ iter 178 438126497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48680722 ↔ P 438126497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 177, value 2. -/
theorem cell7_meet : iter 177 48680722 = iter 177 438126497 := by
  decide +kernel
/-- Cell 8 at j = 330: u = 419 + 330*512 = 169379, B = 97562386, arrivals 98/163. -/
theorem cell8_arrivals :
    iter 98 97562386 = 1 ∧ iter 163 878061473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97562386 ↔ P 878061473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 97562386 ≠ iter k 878061473 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 330: u = 675 + 330*1024 = 338595, B = 195030802, arrivals 134/134. -/
theorem cell9_arrivals :
    iter 134 195030802 = 1 ∧ iter 134 1755277217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195030802 ↔ P 1755277217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 41, value 2783180. -/
theorem cell9_meet : iter 41 195030802 = iter 41 1755277217 := by
  decide +kernel
/-- Cell 10 at j = 330: u = 163 + 330*2048 = 676003, B = 389377810, arrivals 154/149. -/
theorem cell10_arrivals :
    iter 154 389377810 = 1 ∧ iter 149 3504400289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389377810 ↔ P 3504400289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 389377810 ≠ iter k 3504400289 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 330: u = 1187 + 330*4096 = 1352867, B = 779251474, arrivals 82/155. -/
theorem cell11_arrivals :
    iter 82 779251474 = 1 ∧ iter 155 7013263265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 779251474 ↔ P 7013263265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 779251474 ≠ iter k 7013263265 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 330: u = 7331 + 330*8192 = 2710691, B = 1561358098, arrivals 67/175. -/
theorem cell12_arrivals :
    iter 67 1561358098 = 1 ∧ iter 175 14052222881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1561358098 ↔ P 14052222881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 174, value 2. -/
theorem cell12_meet : iter 174 1561358098 = iter 174 14052222881 := by
  decide +kernel
/-- Cell 13 at j = 330: u = 3235 + 330*16384 = 5409955, B = 3116134162, arrivals 157/184. -/
theorem cell13_arrivals :
    iter 157 3116134162 = 1 ∧ iter 184 28045207457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3116134162 ↔ P 28045207457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3116134162 ≠ iter k 28045207457 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 330: u = 11427 + 330*32768 = 10824867, B = 6235123474, arrivals 158/196. -/
theorem cell14_arrivals :
    iter 158 6235123474 = 1 ∧ iter 196 56116111265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6235123474 ↔ P 56116111265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 195, value 2. -/
theorem cell14_meet : iter 195 6235123474 = iter 195 56116111265 := by
  decide +kernel
/-- Cell 16 at j = 330: u = 27811 + 330*131072 = 43281571, B = 24930184978, arrivals 160/141. -/
theorem cell16_arrivals :
    iter 160 24930184978 = 1 ∧ iter 141 224371664801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24930184978 ↔ P 224371664801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 24930184978 ≠ iter k 224371664801 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 330: u = 224419 + 330*262144 = 86731939, B = 49957596946, arrivals 142/169. -/
theorem cell17_arrivals :
    iter 142 49957596946 = 1 ∧ iter 169 449618372513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49957596946 ↔ P 449618372513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 49957596946 ≠ iter k 449618372513 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 330: u = 93347 + 330*524288 = 173108387, B = 99710430994, arrivals 127/143. -/
theorem cell18_arrivals :
    iter 127 99710430994 = 1 ∧ iter 143 897393878945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99710430994 ↔ P 897393878945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 142, value 2. -/
theorem cell18_meet : iter 142 99710430994 = iter 142 897393878945 := by
  decide +kernel
/-- Cell 28 at j = 330: u = 409824419 + 330*452984832 = 149894818979, B = 86339415731986, arrivals 148/213. -/
theorem cell28_arrivals :
    iter 148 86339415731986 = 1 ∧ iter 213 777054741587873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86339415731986 ↔ P 777054741587873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 86339415731986 ≠ iter k 777054741587873 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 330: [8, 10, 11, 13, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 97562386 ≠ iter k 878061473 ∧
    iter k 389377810 ≠ iter k 3504400289 ∧
    iter k 779251474 ≠ iter k 7013263265 ∧
    iter k 3116134162 ≠ iter k 28045207457 ∧
    iter k 24930184978 ≠ iter k 224371664801 ∧
    iter k 49957596946 ≠ iter k 449618372513 ∧
    iter k 86339415731986 ≠ iter k 777054741587873 :=
  ⟨cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ330

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3721.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3721, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3721 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3721.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3721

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










/-- Cell 0 at j = 3721: u = 0 + 3721*2 = 7442, B = 4286674, arrivals 54/84. -/
theorem cell0_arrivals :
    iter 54 4286674 = 1 ∧ iter 84 38580065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4286674 ↔ P 38580065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 83, value 2. -/
theorem cell0_meet : iter 83 4286674 = iter 83 38580065 := by
  decide +kernel
/-- Cell 1 at j = 3721: u = 1 + 3721*4 = 14885, B = 8573842, arrivals 120/101. -/
theorem cell1_arrivals :
    iter 120 8573842 = 1 ∧ iter 101 77164577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8573842 ↔ P 77164577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8573842 ≠ iter k 77164577 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3721: u = 7 + 3721*8 = 29775, B = 17150482, arrivals 121/140. -/
theorem cell2_arrivals :
    iter 121 17150482 = 1 ∧ iter 140 154354337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17150482 ↔ P 154354337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17150482 ≠ iter k 154354337 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3721: u = 11 + 3721*16 = 59547, B = 34299154, arrivals 160/87. -/
theorem cell3_arrivals :
    iter 160 34299154 = 1 ∧ iter 87 308692385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34299154 ↔ P 308692385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34299154 ≠ iter k 308692385 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3721: u = 19 + 3721*32 = 119091, B = 68596498, arrivals 180/180. -/
theorem cell4_arrivals :
    iter 180 68596498 = 1 ∧ iter 180 617368481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68596498 ↔ P 617368481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 52, value 1045343. -/
theorem cell4_meet : iter 52 68596498 = iter 52 617368481 := by
  decide +kernel
/-- Cell 5 at j = 3721: u = 3 + 3721*64 = 238147, B = 137172754, arrivals 135/154. -/
theorem cell5_arrivals :
    iter 135 137172754 = 1 ∧ iter 154 1234554785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137172754 ↔ P 1234554785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 137172754 ≠ iter k 1234554785 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3721: u = 99 + 3721*128 = 476387, B = 274398994, arrivals 163/125. -/
theorem cell6_arrivals :
    iter 163 274398994 = 1 ∧ iter 125 2469590945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274398994 ↔ P 2469590945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 162, value 2. -/
theorem cell6_meet : iter 162 274398994 = iter 162 2469590945 := by
  decide +kernel
/-- Cell 7 at j = 3721: u = 35 + 3721*256 = 952611, B = 548704018, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 548704018 = 1 ∧ iter 156 4938336161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548704018 ↔ P 4938336161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 82398539. -/
theorem cell7_meet : iter 17 548704018 = iter 17 4938336161 := by
  decide +kernel
/-- Cell 8 at j = 3721: u = 419 + 3721*512 = 1905571, B = 1097608978, arrivals 76/76. -/
theorem cell8_arrivals :
    iter 76 1097608978 = 1 ∧ iter 76 9878480801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1097608978 ↔ P 9878480801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 61810220. -/
theorem cell8_meet : iter 20 1097608978 = iter 20 9878480801 := by
  decide +kernel
/-- Cell 9 at j = 3721: u = 675 + 3721*1024 = 3810979, B = 2195123986, arrivals 231/231. -/
theorem cell9_arrivals :
    iter 231 2195123986 = 1 ∧ iter 231 19756115873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2195123986 ↔ P 19756115873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 61807574. -/
theorem cell9_meet : iter 21 2195123986 = iter 21 19756115873 := by
  decide +kernel
/-- Cell 10 at j = 3721: u = 163 + 3721*2048 = 7620771, B = 4389564178, arrivals 232/94. -/
theorem cell10_arrivals :
    iter 232 4389564178 = 1 ∧ iter 94 39506077601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4389564178 ↔ P 39506077601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 231, value 2. -/
theorem cell10_meet : iter 231 4389564178 = iter 231 39506077601 := by
  decide +kernel
/-- Cell 11 at j = 3721: u = 1187 + 3721*4096 = 15242403, B = 8779624210, arrivals 168/187. -/
theorem cell11_arrivals :
    iter 168 8779624210 = 1 ∧ iter 187 79016617889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8779624210 ↔ P 79016617889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8779624210 ≠ iter k 79016617889 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3721: u = 7331 + 3721*8192 = 30489763, B = 17562103570, arrivals 80/150. -/
theorem cell12_arrivals :
    iter 80 17562103570 = 1 ∧ iter 150 158058932129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17562103570 ↔ P 158058932129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 149, value 2. -/
theorem cell12_meet : iter 149 17562103570 = iter 149 158058932129 := by
  decide +kernel
/-- Cell 13 at j = 3721: u = 3235 + 3721*16384 = 60968099, B = 35117625106, arrivals 151/151. -/
theorem cell13_arrivals :
    iter 151 35117625106 = 1 ∧ iter 151 316058625953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35117625106 ↔ P 316058625953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 53, value 3303443. -/
theorem cell13_meet : iter 53 35117625106 = iter 53 316058625953 := by
  decide +kernel
/-- Cell 14 at j = 3721: u = 11427 + 3721*32768 = 121941155, B = 70238105362, arrivals 182/163. -/
theorem cell14_arrivals :
    iter 182 70238105362 = 1 ∧ iter 163 632142948257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70238105362 ↔ P 632142948257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 70238105362 ≠ iter k 632142948257 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3721: u = 27811 + 3721*131072 = 487746723, B = 280942112530, arrivals 192/200. -/
theorem cell16_arrivals :
    iter 192 280942112530 = 1 ∧ iter 200 2528479012769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280942112530 ↔ P 2528479012769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 199, value 2. -/
theorem cell16_meet : iter 199 280942112530 = iter 199 2528479012769 := by
  decide +kernel
/-- Cell 17 at j = 3721: u = 224419 + 3721*262144 = 975662243, B = 561981452050, arrivals 136/212. -/
theorem cell17_arrivals :
    iter 136 561981452050 = 1 ∧ iter 212 5057833068449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561981452050 ↔ P 5057833068449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 211, value 2. -/
theorem cell17_meet : iter 211 561981452050 = iter 211 5057833068449 := by
  decide +kernel
/-- Cell 18 at j = 3721: u = 93347 + 3721*524288 = 1950968995, B = 1123758141202, arrivals 175/175. -/
theorem cell18_arrivals :
    iter 175 1123758141202 = 1 ∧ iter 175 10113823270817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1123758141202 ↔ P 10113823270817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 91, value 49664. -/
theorem cell18_meet : iter 91 1123758141202 = iter 91 10113823270817 := by
  decide +kernel
/-- Cell 28 at j = 3721: u = 409824419 + 3721*452984832 = 1685966384291, B = 971116637351698, arrivals 210/210. -/
theorem cell28_arrivals :
    iter 210 971116637351698 = 1 ∧ iter 210 8740049736165281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 971116637351698 ↔ P 8740049736165281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 456239507330. -/
theorem cell28_meet : iter 38 971116637351698 = iter 38 8740049736165281 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3721: [1, 2, 3, 5, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8573842 ≠ iter k 77164577 ∧
    iter k 17150482 ≠ iter k 154354337 ∧
    iter k 34299154 ≠ iter k 308692385 ∧
    iter k 137172754 ≠ iter k 1234554785 ∧
    iter k 8779624210 ≠ iter k 79016617889 ∧
    iter k 70238105362 ≠ iter k 632142948257 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3721

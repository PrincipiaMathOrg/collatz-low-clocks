set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1823.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1823, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1823 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1823.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1823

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










/-- Cell 0 at j = 1823: u = 0 + 1823*2 = 3646, B = 2100178, arrivals 102/194. -/
theorem cell0_arrivals :
    iter 102 2100178 = 1 ∧ iter 194 18901601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2100178 ↔ P 18901601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 193, value 2. -/
theorem cell0_meet : iter 193 2100178 = iter 193 18901601 := by
  decide +kernel
/-- Cell 1 at j = 1823: u = 1 + 1823*4 = 7293, B = 4200850, arrivals 157/157. -/
theorem cell1_arrivals :
    iter 157 4200850 = 1 ∧ iter 157 37807649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4200850 ↔ P 37807649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 36, value 7895. -/
theorem cell1_meet : iter 36 4200850 = iter 36 37807649 := by
  decide +kernel
/-- Cell 2 at j = 1823: u = 7 + 1823*8 = 14591, B = 8404498, arrivals 88/104. -/
theorem cell2_arrivals :
    iter 88 8404498 = 1 ∧ iter 104 75640481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8404498 ↔ P 75640481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 103, value 2. -/
theorem cell2_meet : iter 103 8404498 = iter 103 75640481 := by
  decide +kernel
/-- Cell 3 at j = 1823: u = 11 + 1823*16 = 29179, B = 16807186, arrivals 216/113. -/
theorem cell3_arrivals :
    iter 216 16807186 = 1 ∧ iter 113 151264673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16807186 ↔ P 151264673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16807186 ≠ iter k 151264673 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1823: u = 19 + 1823*32 = 58355, B = 33612562, arrivals 57/179. -/
theorem cell4_arrivals :
    iter 57 33612562 = 1 ∧ iter 179 302513057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33612562 ↔ P 302513057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 178, value 2. -/
theorem cell4_meet : iter 178 33612562 = iter 178 302513057 := by
  decide +kernel
/-- Cell 5 at j = 1823: u = 3 + 1823*64 = 116675, B = 67204882, arrivals 96/199. -/
theorem cell5_arrivals :
    iter 96 67204882 = 1 ∧ iter 199 604843937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67204882 ↔ P 604843937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 67204882 ≠ iter k 604843937 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1823: u = 99 + 1823*128 = 233443, B = 134463250, arrivals 97/154. -/
theorem cell6_arrivals :
    iter 97 134463250 = 1 ∧ iter 154 1210169249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134463250 ↔ P 1210169249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 134463250 ≠ iter k 1210169249 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1823: u = 35 + 1823*256 = 466723, B = 268832530, arrivals 93/93. -/
theorem cell7_arrivals :
    iter 93 268832530 = 1 ∧ iter 93 2419492769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268832530 ↔ P 2419492769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 60555620. -/
theorem cell7_meet : iter 18 268832530 = iter 18 2419492769 := by
  decide +kernel
/-- Cell 8 at j = 1823: u = 419 + 1823*512 = 933795, B = 537866002, arrivals 221/221. -/
theorem cell8_arrivals :
    iter 221 537866002 = 1 ∧ iter 221 4840794017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537866002 ↔ P 4840794017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 8518817. -/
theorem cell8_meet : iter 25 537866002 = iter 25 4840794017 := by
  decide +kernel
/-- Cell 9 at j = 1823: u = 675 + 1823*1024 = 1867427, B = 1075638034, arrivals 111/222. -/
theorem cell9_arrivals :
    iter 111 1075638034 = 1 ∧ iter 222 9680742305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1075638034 ↔ P 9680742305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1075638034 ≠ iter k 9680742305 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1823: u = 163 + 1823*2048 = 3733667, B = 2150592274, arrivals 96/223. -/
theorem cell10_arrivals :
    iter 96 2150592274 = 1 ∧ iter 223 19355330465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2150592274 ↔ P 19355330465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2150592274 ≠ iter k 19355330465 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1823: u = 1187 + 1823*4096 = 7468195, B = 4301680402, arrivals 167/205. -/
theorem cell11_arrivals :
    iter 167 4301680402 = 1 ∧ iter 205 38715123617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4301680402 ↔ P 38715123617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 204, value 2. -/
theorem cell11_meet : iter 204 4301680402 = iter 204 38715123617 := by
  decide +kernel
/-- Cell 12 at j = 1823: u = 7331 + 1823*8192 = 14941347, B = 8606215954, arrivals 114/168. -/
theorem cell12_arrivals :
    iter 114 8606215954 = 1 ∧ iter 168 77455943585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8606215954 ↔ P 77455943585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 167, value 2. -/
theorem cell12_meet : iter 167 8606215954 = iter 167 77455943585 := by
  decide +kernel
/-- Cell 13 at j = 1823: u = 3235 + 1823*16384 = 29871267, B = 17205849874, arrivals 183/226. -/
theorem cell13_arrivals :
    iter 183 17205849874 = 1 ∧ iter 226 154852648865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17205849874 ↔ P 154852648865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17205849874 ≠ iter k 154852648865 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1823: u = 11427 + 1823*32768 = 59747491, B = 34414554898, arrivals 189/124. -/
theorem cell14_arrivals :
    iter 189 34414554898 = 1 ∧ iter 124 309730994081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34414554898 ↔ P 309730994081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 34414554898 ≠ iter k 309730994081 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1823: u = 27811 + 1823*131072 = 238972067, B = 137647910674, arrivals 164/229. -/
theorem cell16_arrivals :
    iter 164 137647910674 = 1 ∧ iter 229 1238831196065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137647910674 ↔ P 1238831196065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 137647910674 ≠ iter k 1238831196065 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1823: u = 224419 + 1823*262144 = 478112931, B = 275393048338, arrivals 192/127. -/
theorem cell17_arrivals :
    iter 192 275393048338 = 1 ∧ iter 127 2478537435041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275393048338 ↔ P 2478537435041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 275393048338 ≠ iter k 2478537435041 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1823: u = 93347 + 1823*524288 = 955870371, B = 550581333778, arrivals 104/166. -/
theorem cell18_arrivals :
    iter 104 550581333778 = 1 ∧ iter 166 4955232004001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550581333778 ↔ P 4955232004001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 165, value 2. -/
theorem cell18_meet : iter 165 550581333778 = iter 165 4955232004001 := by
  decide +kernel
/-- Cell 28 at j = 1823: u = 409824419 + 1823*452984832 = 826201173155, B = 475891875737362, arrivals 190/193. -/
theorem cell28_arrivals :
    iter 190 475891875737362 = 1 ∧ iter 193 4283026881636257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475891875737362 ↔ P 4283026881636257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 475891875737362 ≠ iter k 4283026881636257 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1823: [3, 5, 6, 9, 10, 13, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16807186 ≠ iter k 151264673 ∧
    iter k 67204882 ≠ iter k 604843937 ∧
    iter k 134463250 ≠ iter k 1210169249 ∧
    iter k 1075638034 ≠ iter k 9680742305 ∧
    iter k 2150592274 ≠ iter k 19355330465 ∧
    iter k 17205849874 ≠ iter k 154852648865 ∧
    iter k 34414554898 ≠ iter k 309730994081 ∧
    iter k 137647910674 ≠ iter k 1238831196065 ∧
    iter k 275393048338 ≠ iter k 2478537435041 ∧
    iter k 475891875737362 ≠ iter k 4283026881636257 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1823

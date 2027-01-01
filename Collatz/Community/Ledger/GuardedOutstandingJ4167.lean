set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4167.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4167, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4167 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4167.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4167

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










/-- Cell 0 at j = 4167: u = 0 + 4167*2 = 8334, B = 4800466, arrivals 200/154. -/
theorem cell0_arrivals :
    iter 200 4800466 = 1 ∧ iter 154 43204193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4800466 ↔ P 43204193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 199, value 2. -/
theorem cell0_meet : iter 199 4800466 = iter 199 43204193 := by
  decide +kernel
/-- Cell 1 at j = 4167: u = 1 + 4167*4 = 16669, B = 9601426, arrivals 66/117. -/
theorem cell1_arrivals :
    iter 66 9601426 = 1 ∧ iter 117 86412833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9601426 ↔ P 86412833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9601426 ≠ iter k 86412833 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4167: u = 7 + 4167*8 = 33343, B = 19205650, arrivals 175/278. -/
theorem cell2_arrivals :
    iter 175 19205650 = 1 ∧ iter 278 172850849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19205650 ↔ P 172850849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19205650 ≠ iter k 172850849 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4167: u = 11 + 4167*16 = 66683, B = 38409490, arrivals 100/130. -/
theorem cell3_arrivals :
    iter 100 38409490 = 1 ∧ iter 130 345685409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38409490 ↔ P 345685409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 129, value 2. -/
theorem cell3_meet : iter 129 38409490 = iter 129 345685409 := by
  decide +kernel
/-- Cell 4 at j = 4167: u = 19 + 4167*32 = 133363, B = 76817170, arrivals 120/242. -/
theorem cell4_arrivals :
    iter 120 76817170 = 1 ∧ iter 242 691354529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76817170 ↔ P 691354529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 241, value 2. -/
theorem cell4_meet : iter 241 76817170 = iter 241 691354529 := by
  decide +kernel
/-- Cell 5 at j = 4167: u = 3 + 4167*64 = 266691, B = 153614098, arrivals 186/186. -/
theorem cell5_arrivals :
    iter 186 153614098 = 1 ∧ iter 186 1382526881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153614098 ↔ P 1382526881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 21896705. -/
theorem cell5_meet : iter 25 153614098 = iter 25 1382526881 := by
  decide +kernel
/-- Cell 6 at j = 4167: u = 99 + 4167*128 = 533475, B = 307281682, arrivals 122/141. -/
theorem cell6_arrivals :
    iter 122 307281682 = 1 ∧ iter 141 2765535137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307281682 ↔ P 2765535137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 307281682 ≠ iter k 2765535137 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4167: u = 35 + 4167*256 = 1066787, B = 614469394, arrivals 156/134. -/
theorem cell7_arrivals :
    iter 156 614469394 = 1 ∧ iter 134 5530224545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614469394 ↔ P 5530224545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 155, value 2. -/
theorem cell7_meet : iter 155 614469394 = iter 155 5530224545 := by
  decide +kernel
/-- Cell 8 at j = 4167: u = 419 + 4167*512 = 2133923, B = 1229139730, arrivals 143/135. -/
theorem cell8_arrivals :
    iter 143 1229139730 = 1 ∧ iter 135 11062257569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1229139730 ↔ P 11062257569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 142, value 2. -/
theorem cell8_meet : iter 142 1229139730 = iter 142 11062257569 := by
  decide +kernel
/-- Cell 9 at j = 4167: u = 675 + 4167*1024 = 4267683, B = 2458185490, arrivals 125/136. -/
theorem cell9_arrivals :
    iter 125 2458185490 = 1 ∧ iter 136 22123669409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2458185490 ↔ P 22123669409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2458185490 ≠ iter k 22123669409 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4167: u = 163 + 4167*2048 = 8534179, B = 4915687186, arrivals 164/159. -/
theorem cell10_arrivals :
    iter 164 4915687186 = 1 ∧ iter 159 44241184673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4915687186 ↔ P 44241184673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4915687186 ≠ iter k 44241184673 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4167: u = 1187 + 4167*4096 = 17069219, B = 9831870226, arrivals 127/249. -/
theorem cell11_arrivals :
    iter 127 9831870226 = 1 ∧ iter 249 88486832033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9831870226 ↔ P 88486832033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 248, value 2. -/
theorem cell11_meet : iter 248 9831870226 = iter 248 88486832033 := by
  decide +kernel
/-- Cell 12 at j = 4167: u = 7331 + 4167*8192 = 34143395, B = 19666595602, arrivals 185/250. -/
theorem cell12_arrivals :
    iter 185 19666595602 = 1 ∧ iter 250 176999360417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19666595602 ↔ P 176999360417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19666595602 ≠ iter k 176999360417 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4167: u = 3235 + 4167*16384 = 68275363, B = 39326609170, arrivals 213/213. -/
theorem cell13_arrivals :
    iter 213 39326609170 = 1 ∧ iter 213 353939482529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39326609170 ↔ P 353939482529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 236759861. -/
theorem cell13_meet : iter 47 39326609170 = iter 47 353939482529 := by
  decide +kernel
/-- Cell 14 at j = 4167: u = 11427 + 4167*32768 = 136555683, B = 78656073490, arrivals 168/168. -/
theorem cell14_arrivals :
    iter 168 78656073490 = 1 ∧ iter 168 707904661409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78656073490 ↔ P 707904661409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 57, value 12485837. -/
theorem cell14_meet : iter 57 78656073490 = iter 57 707904661409 := by
  decide +kernel
/-- Cell 16 at j = 4167: u = 27811 + 4167*131072 = 546204835, B = 314613985042, arrivals 254/116. -/
theorem cell16_arrivals :
    iter 254 314613985042 = 1 ∧ iter 116 2831525865377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314613985042 ↔ P 2831525865377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 253, value 2. -/
theorem cell16_meet : iter 253 314613985042 = iter 253 2831525865377 := by
  decide +kernel
/-- Cell 17 at j = 4167: u = 224419 + 4167*262144 = 1092578467, B = 629325197074, arrivals 144/255. -/
theorem cell17_arrivals :
    iter 144 629325197074 = 1 ∧ iter 255 5663926773665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 629325197074 ↔ P 5663926773665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 629325197074 ≠ iter k 5663926773665 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4167: u = 93347 + 4167*524288 = 2184801443, B = 1258445631250, arrivals 118/294. -/
theorem cell18_arrivals :
    iter 118 1258445631250 = 1 ∧ iter 294 11326010681249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1258445631250 ↔ P 11326010681249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 293, value 2. -/
theorem cell18_meet : iter 293 1258445631250 = iter 293 11326010681249 := by
  decide +kernel
/-- Cell 28 at j = 4167: u = 409824419 + 4167*452984832 = 1887997619363, B = 1087486628753170, arrivals 172/161. -/
theorem cell28_arrivals :
    iter 172 1087486628753170 = 1 ∧ iter 161 9787379658778529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1087486628753170 ↔ P 9787379658778529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1087486628753170 ≠ iter k 9787379658778529 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 4167: [1, 2, 6, 9, 10, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9601426 ≠ iter k 86412833 ∧
    iter k 19205650 ≠ iter k 172850849 ∧
    iter k 307281682 ≠ iter k 2765535137 ∧
    iter k 2458185490 ≠ iter k 22123669409 ∧
    iter k 4915687186 ≠ iter k 44241184673 ∧
    iter k 19666595602 ≠ iter k 176999360417 ∧
    iter k 629325197074 ≠ iter k 5663926773665 ∧
    iter k 1087486628753170 ≠ iter k 9787379658778529 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4167

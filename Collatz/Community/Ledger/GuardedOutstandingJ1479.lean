set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1479.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1479, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1479 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1479.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1479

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










/-- Cell 0 at j = 1479: u = 0 + 1479*2 = 2958, B = 1703890, arrivals 59/162. -/
theorem cell0_arrivals :
    iter 59 1703890 = 1 ∧ iter 162 15335009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1703890 ↔ P 15335009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1703890 ≠ iter k 15335009 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1479: u = 1 + 1479*4 = 5917, B = 3408274, arrivals 144/125. -/
theorem cell1_arrivals :
    iter 144 3408274 = 1 ∧ iter 125 30674465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3408274 ↔ P 30674465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3408274 ≠ iter k 30674465 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1479: u = 7 + 1479*8 = 11839, B = 6819346, arrivals 164/164. -/
theorem cell2_arrivals :
    iter 164 6819346 = 1 ∧ iter 164 61374113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6819346 ↔ P 61374113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 20, value 1152065. -/
theorem cell2_meet : iter 20 6819346 = iter 20 61374113 := by
  decide +kernel
/-- Cell 3 at j = 1479: u = 11 + 1479*16 = 23675, B = 13636882, arrivals 146/119. -/
theorem cell3_arrivals :
    iter 146 13636882 = 1 ∧ iter 119 122731937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13636882 ↔ P 122731937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13636882 ≠ iter k 122731937 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1479: u = 19 + 1479*32 = 47347, B = 27271954, arrivals 147/93. -/
theorem cell4_arrivals :
    iter 147 27271954 = 1 ∧ iter 93 245447585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27271954 ↔ P 245447585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 146, value 2. -/
theorem cell4_meet : iter 146 27271954 = iter 146 245447585 := by
  decide +kernel
/-- Cell 5 at j = 1479: u = 3 + 1479*64 = 94659, B = 54523666, arrivals 148/148. -/
theorem cell5_arrivals :
    iter 148 54523666 = 1 ∧ iter 148 490712993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54523666 ↔ P 490712993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 6908444. -/
theorem cell5_meet : iter 22 54523666 = iter 22 490712993 := by
  decide +kernel
/-- Cell 6 at j = 1479: u = 99 + 1479*128 = 189411, B = 109100818, arrivals 144/84. -/
theorem cell6_arrivals :
    iter 144 109100818 = 1 ∧ iter 84 981907361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109100818 ↔ P 981907361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 143, value 2. -/
theorem cell6_meet : iter 143 109100818 = iter 143 981907361 := by
  decide +kernel
/-- Cell 7 at j = 1479: u = 35 + 1479*256 = 378659, B = 218107666, arrivals 123/150. -/
theorem cell7_arrivals :
    iter 123 218107666 = 1 ∧ iter 150 1962968993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218107666 ↔ P 1962968993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 218107666 ≠ iter k 1962968993 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1479: u = 419 + 1479*512 = 757667, B = 436416274, arrivals 170/151. -/
theorem cell8_arrivals :
    iter 170 436416274 = 1 ∧ iter 151 3927746465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436416274 ↔ P 3927746465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 436416274 ≠ iter k 3927746465 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1479: u = 675 + 1479*1024 = 1515171, B = 872738578, arrivals 95/95. -/
theorem cell9_arrivals :
    iter 95 872738578 = 1 ∧ iter 95 7854647201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 872738578 ↔ P 7854647201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 44, value 518933. -/
theorem cell9_meet : iter 44 872738578 = iter 44 7854647201 := by
  decide +kernel
/-- Cell 10 at j = 1479: u = 163 + 1479*2048 = 3029155, B = 1744793362, arrivals 99/218. -/
theorem cell10_arrivals :
    iter 99 1744793362 = 1 ∧ iter 218 15703140257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1744793362 ↔ P 15703140257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1744793362 ≠ iter k 15703140257 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1479: u = 1187 + 1479*4096 = 6059171, B = 3490082578, arrivals 211/154. -/
theorem cell11_arrivals :
    iter 211 3490082578 = 1 ∧ iter 154 31410743201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3490082578 ↔ P 31410743201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3490082578 ≠ iter k 31410743201 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1479: u = 7331 + 1479*8192 = 12123299, B = 6983020306, arrivals 128/128. -/
theorem cell12_arrivals :
    iter 128 6983020306 = 1 ∧ iter 128 62847182753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6983020306 ↔ P 62847182753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 87, value 133319. -/
theorem cell12_meet : iter 87 6983020306 = iter 87 62847182753 := by
  decide +kernel
/-- Cell 13 at j = 1479: u = 3235 + 1479*16384 = 24235171, B = 13959458578, arrivals 137/251. -/
theorem cell13_arrivals :
    iter 137 13959458578 = 1 ∧ iter 251 125635127201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13959458578 ↔ P 125635127201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 250, value 2. -/
theorem cell13_meet : iter 250 13959458578 = iter 250 125635127201 := by
  decide +kernel
/-- Cell 14 at j = 1479: u = 11427 + 1479*32768 = 48475299, B = 27921772306, arrivals 176/168. -/
theorem cell14_arrivals :
    iter 176 27921772306 = 1 ∧ iter 168 251295950753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27921772306 ↔ P 251295950753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 175, value 2. -/
theorem cell14_meet : iter 175 27921772306 = iter 175 251295950753 := by
  decide +kernel
/-- Cell 16 at j = 1479: u = 27811 + 1479*131072 = 193883299, B = 111676780306, arrivals 154/159. -/
theorem cell16_arrivals :
    iter 154 111676780306 = 1 ∧ iter 159 1005091022753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111676780306 ↔ P 1005091022753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 111676780306 ≠ iter k 1005091022753 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1479: u = 224419 + 1479*262144 = 387935395, B = 223450787602, arrivals 198/133. -/
theorem cell17_arrivals :
    iter 198 223450787602 = 1 ∧ iter 133 2011057088417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223450787602 ↔ P 2011057088417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 223450787602 ≠ iter k 2011057088417 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1479: u = 93347 + 1479*524288 = 775515299, B = 446696812306, arrivals 226/226. -/
theorem cell18_arrivals :
    iter 226 446696812306 = 1 ∧ iter 226 4020271310753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446696812306 ↔ P 4020271310753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 216, value 11. -/
theorem cell18_meet : iter 216 446696812306 = iter 216 4020271310753 := by
  decide +kernel
/-- Cell 28 at j = 1479: u = 409824419 + 1479*452984832 = 670374390947, B = 386135649185554, arrivals 250/250. -/
theorem cell28_arrivals :
    iter 250 386135649185554 = 1 ∧ iter 250 3475220842669985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386135649185554 ↔ P 3475220842669985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 62, value 17239227833. -/
theorem cell28_meet : iter 62 386135649185554 = iter 62 3475220842669985 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1479: [0, 1, 3, 7, 8, 10, 11, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1703890 ≠ iter k 15335009 ∧
    iter k 3408274 ≠ iter k 30674465 ∧
    iter k 13636882 ≠ iter k 122731937 ∧
    iter k 218107666 ≠ iter k 1962968993 ∧
    iter k 436416274 ≠ iter k 3927746465 ∧
    iter k 1744793362 ≠ iter k 15703140257 ∧
    iter k 3490082578 ≠ iter k 31410743201 ∧
    iter k 111676780306 ≠ iter k 1005091022753 ∧
    iter k 223450787602 ≠ iter k 2011057088417 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1479

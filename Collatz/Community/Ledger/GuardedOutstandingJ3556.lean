set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3556.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3556, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3556 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3556.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3556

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










/-- Cell 0 at j = 3556: u = 0 + 3556*2 = 7112, B = 4096594, arrivals 149/125. -/
theorem cell0_arrivals :
    iter 149 4096594 = 1 ∧ iter 125 36869345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4096594 ↔ P 36869345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 4096594 = iter 148 36869345 := by
  decide +kernel
/-- Cell 1 at j = 3556: u = 1 + 3556*4 = 14225, B = 8193682, arrivals 104/123. -/
theorem cell1_arrivals :
    iter 104 8193682 = 1 ∧ iter 123 73743137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8193682 ↔ P 73743137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8193682 ≠ iter k 73743137 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3556: u = 7 + 3556*8 = 28455, B = 16390162, arrivals 127/127. -/
theorem cell2_arrivals :
    iter 127 16390162 = 1 ∧ iter 127 147511457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16390162 ↔ P 147511457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 99, value 1505. -/
theorem cell2_meet : iter 99 16390162 = iter 99 147511457 := by
  decide +kernel
/-- Cell 3 at j = 3556: u = 11 + 3556*16 = 56907, B = 32778514, arrivals 128/160. -/
theorem cell3_arrivals :
    iter 128 32778514 = 1 ∧ iter 160 295006625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32778514 ↔ P 295006625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 32778514 = iter 159 295006625 := by
  decide +kernel
/-- Cell 4 at j = 3556: u = 19 + 3556*32 = 113811, B = 65555218, arrivals 134/134. -/
theorem cell4_arrivals :
    iter 134 65555218 = 1 ∧ iter 134 589996961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65555218 ↔ P 589996961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 19, value 2461097. -/
theorem cell4_meet : iter 19 65555218 = iter 19 589996961 := by
  decide +kernel
/-- Cell 5 at j = 3556: u = 3 + 3556*64 = 227587, B = 131090194, arrivals 192/173. -/
theorem cell5_arrivals :
    iter 192 131090194 = 1 ∧ iter 173 1179811745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131090194 ↔ P 1179811745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 131090194 ≠ iter k 1179811745 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3556: u = 99 + 3556*128 = 455267, B = 262233874, arrivals 131/117. -/
theorem cell6_arrivals :
    iter 131 262233874 = 1 ∧ iter 117 2360104865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262233874 ↔ P 2360104865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 130, value 2. -/
theorem cell6_meet : iter 130 262233874 = iter 130 2360104865 := by
  decide +kernel
/-- Cell 7 at j = 3556: u = 35 + 3556*256 = 910371, B = 524373778, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 524373778 = 1 ∧ iter 110 4719364001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524373778 ↔ P 4719364001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 52496588. -/
theorem cell7_meet : iter 16 524373778 = iter 16 4719364001 := by
  decide +kernel
/-- Cell 8 at j = 3556: u = 419 + 3556*512 = 1821091, B = 1048948498, arrivals 133/130. -/
theorem cell8_arrivals :
    iter 133 1048948498 = 1 ∧ iter 130 9440536481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1048948498 ↔ P 9440536481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1048948498 ≠ iter k 9440536481 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3556: u = 675 + 3556*1024 = 3642019, B = 2097803026, arrivals 158/169. -/
theorem cell9_arrivals :
    iter 158 2097803026 = 1 ∧ iter 169 18880227233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2097803026 ↔ P 18880227233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2097803026 ≠ iter k 18880227233 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3556: u = 163 + 3556*2048 = 7282851, B = 4194922258, arrivals 243/308. -/
theorem cell10_arrivals :
    iter 243 4194922258 = 1 ∧ iter 308 37754300321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4194922258 ↔ P 37754300321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4194922258 ≠ iter k 37754300321 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3556: u = 1187 + 3556*4096 = 14566563, B = 8390340370, arrivals 152/152. -/
theorem cell11_arrivals :
    iter 152 8390340370 = 1 ∧ iter 152 75513063329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8390340370 ↔ P 75513063329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 39, value 1970930. -/
theorem cell11_meet : iter 39 8390340370 = iter 39 75513063329 := by
  decide +kernel
/-- Cell 12 at j = 3556: u = 7331 + 3556*8192 = 29138083, B = 16783535890, arrivals 137/180. -/
theorem cell12_arrivals :
    iter 137 16783535890 = 1 ∧ iter 180 151051823009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16783535890 ↔ P 151051823009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16783535890 ≠ iter k 151051823009 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3556: u = 3235 + 3556*16384 = 58264739, B = 33560489746, arrivals 138/246. -/
theorem cell13_arrivals :
    iter 138 33560489746 = 1 ∧ iter 246 302044407713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33560489746 ↔ P 302044407713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 245, value 2. -/
theorem cell13_meet : iter 245 33560489746 = iter 245 302044407713 := by
  decide +kernel
/-- Cell 14 at j = 3556: u = 11427 + 3556*32768 = 116534435, B = 67123834642, arrivals 117/201. -/
theorem cell14_arrivals :
    iter 117 67123834642 = 1 ∧ iter 201 604114511777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67123834642 ↔ P 604114511777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 200, value 2. -/
theorem cell14_meet : iter 200 67123834642 = iter 200 604114511777 := by
  decide +kernel
/-- Cell 16 at j = 3556: u = 27811 + 3556*131072 = 466119843, B = 268485029650, arrivals 249/230. -/
theorem cell16_arrivals :
    iter 249 268485029650 = 1 ∧ iter 230 2416365266849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268485029650 ↔ P 2416365266849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 268485029650 ≠ iter k 2416365266849 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3556: u = 224419 + 3556*262144 = 932408483, B = 537067286290, arrivals 185/185. -/
theorem cell17_arrivals :
    iter 185 537067286290 = 1 ∧ iter 185 4833605576609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537067286290 ↔ P 4833605576609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 48, value 59876516. -/
theorem cell17_meet : iter 48 537067286290 = iter 48 4833605576609 := by
  decide +kernel
/-- Cell 18 at j = 3556: u = 93347 + 3556*524288 = 1864461475, B = 1073929809682, arrivals 205/205. -/
theorem cell18_arrivals :
    iter 205 1073929809682 = 1 ∧ iter 205 9665368287137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1073929809682 ↔ P 9665368287137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 87, value 20503253. -/
theorem cell18_meet : iter 87 1073929809682 = iter 87 9665368287137 := by
  decide +kernel
/-- Cell 28 at j = 3556: u = 409824419 + 3556*452984832 = 1611223887011, B = 928064958918418, arrivals 359/248. -/
theorem cell28_arrivals :
    iter 359 928064958918418 = 1 ∧ iter 248 8352584630265761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 928064958918418 ↔ P 8352584630265761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 928064958918418 ≠ iter k 8352584630265761 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3556: [1, 5, 8, 9, 10, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8193682 ≠ iter k 73743137 ∧
    iter k 131090194 ≠ iter k 1179811745 ∧
    iter k 1048948498 ≠ iter k 9440536481 ∧
    iter k 2097803026 ≠ iter k 18880227233 ∧
    iter k 4194922258 ≠ iter k 37754300321 ∧
    iter k 16783535890 ≠ iter k 151051823009 ∧
    iter k 268485029650 ≠ iter k 2416365266849 ∧
    iter k 928064958918418 ≠ iter k 8352584630265761 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3556

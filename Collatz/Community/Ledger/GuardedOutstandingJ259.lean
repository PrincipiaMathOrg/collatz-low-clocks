set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 259.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 259, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 259 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 259.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ259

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










/-- Cell 0 at j = 259: u = 0 + 259*2 = 518, B = 298450, arrivals 66/66. -/
theorem cell0_arrivals :
    iter 66 298450 = 1 ∧ iter 66 2686049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298450 ↔ P 2686049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 51, value 38. -/
theorem cell0_meet : iter 51 298450 = iter 51 2686049 := by
  decide +kernel
/-- Cell 1 at j = 259: u = 1 + 259*4 = 1037, B = 597394, arrivals 105/132. -/
theorem cell1_arrivals :
    iter 105 597394 = 1 ∧ iter 132 5376545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597394 ↔ P 5376545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 597394 ≠ iter k 5376545 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 259: u = 7 + 259*8 = 2079, B = 1197586, arrivals 125/98. -/
theorem cell2_arrivals :
    iter 125 1197586 = 1 ∧ iter 98 10778273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1197586 ↔ P 10778273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1197586 ≠ iter k 10778273 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 259: u = 11 + 259*16 = 4155, B = 2393362, arrivals 210/210. -/
theorem cell3_arrivals :
    iter 210 2393362 = 1 ∧ iter 210 21540257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2393362 ↔ P 21540257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 127, value 2855. -/
theorem cell3_meet : iter 127 2393362 = iter 127 21540257 := by
  decide +kernel
/-- Cell 4 at j = 259: u = 19 + 259*32 = 8307, B = 4784914, arrivals 154/135. -/
theorem cell4_arrivals :
    iter 154 4784914 = 1 ∧ iter 135 43064225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4784914 ↔ P 43064225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 4784914 ≠ iter k 43064225 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 259: u = 3 + 259*64 = 16579, B = 9549586, arrivals 71/258. -/
theorem cell5_arrivals :
    iter 71 9549586 = 1 ∧ iter 258 85946273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9549586 ↔ P 85946273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 9549586 ≠ iter k 85946273 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 259: u = 99 + 259*128 = 33251, B = 19152658, arrivals 156/99. -/
theorem cell6_arrivals :
    iter 156 19152658 = 1 ∧ iter 99 172373921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19152658 ↔ P 172373921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 19152658 ≠ iter k 172373921 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 259: u = 35 + 259*256 = 66339, B = 38211346, arrivals 76/100. -/
theorem cell7_arrivals :
    iter 76 38211346 = 1 ∧ iter 100 343902113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38211346 ↔ P 343902113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 99, value 2. -/
theorem cell7_meet : iter 99 38211346 = iter 99 343902113 := by
  decide +kernel
/-- Cell 8 at j = 259: u = 419 + 259*512 = 133027, B = 76623634, arrivals 158/196. -/
theorem cell8_arrivals :
    iter 158 76623634 = 1 ∧ iter 196 689612705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76623634 ↔ P 689612705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 195, value 2. -/
theorem cell8_meet : iter 195 76623634 = iter 195 689612705 := by
  decide +kernel
/-- Cell 9 at j = 259: u = 675 + 259*1024 = 265891, B = 153153298, arrivals 94/94. -/
theorem cell9_arrivals :
    iter 94 153153298 = 1 ∧ iter 94 1378379681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153153298 ↔ P 1378379681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 36, value 287813. -/
theorem cell9_meet : iter 36 153153298 = iter 36 1378379681 := by
  decide +kernel
/-- Cell 10 at j = 259: u = 163 + 259*2048 = 530595, B = 305622802, arrivals 244/141. -/
theorem cell10_arrivals :
    iter 244 305622802 = 1 ∧ iter 141 2750605217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305622802 ↔ P 2750605217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 305622802 ≠ iter k 2750605217 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 259: u = 1187 + 259*4096 = 1062051, B = 611741458, arrivals 77/245. -/
theorem cell11_arrivals :
    iter 77 611741458 = 1 ∧ iter 245 5505673121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611741458 ↔ P 5505673121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 244, value 2. -/
theorem cell11_meet : iter 244 611741458 = iter 244 5505673121 := by
  decide +kernel
/-- Cell 12 at j = 259: u = 7331 + 259*8192 = 2129059, B = 1226338066, arrivals 157/162. -/
theorem cell12_arrivals :
    iter 157 1226338066 = 1 ∧ iter 162 11037042593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1226338066 ↔ P 11037042593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1226338066 ≠ iter k 11037042593 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 259: u = 3235 + 259*16384 = 4246691, B = 2446094098, arrivals 163/144. -/
theorem cell13_arrivals :
    iter 163 2446094098 = 1 ∧ iter 144 22014846881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2446094098 ↔ P 22014846881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2446094098 ≠ iter k 22014846881 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 259: u = 11427 + 259*32768 = 8498339, B = 4895043346, arrivals 183/183. -/
theorem cell14_arrivals :
    iter 183 4895043346 = 1 ∧ iter 183 44055390113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4895043346 ↔ P 44055390113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 79, value 3647. -/
theorem cell14_meet : iter 79 4895043346 = iter 79 44055390113 := by
  decide +kernel
/-- Cell 16 at j = 259: u = 27811 + 259*131072 = 33975459, B = 19569864466, arrivals 109/109. -/
theorem cell16_arrivals :
    iter 109 19569864466 = 1 ∧ iter 109 176128780193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19569864466 ↔ P 176128780193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 15515048. -/
theorem cell16_meet : iter 42 19569864466 = iter 42 176128780193 := by
  decide +kernel
/-- Cell 17 at j = 259: u = 224419 + 259*262144 = 68119715, B = 39236955922, arrivals 186/205. -/
theorem cell17_arrivals :
    iter 186 39236955922 = 1 ∧ iter 205 353132603297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39236955922 ↔ P 353132603297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 39236955922 ≠ iter k 353132603297 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 259: u = 93347 + 259*524288 = 135883939, B = 78269148946, arrivals 87/149. -/
theorem cell18_arrivals :
    iter 87 78269148946 = 1 ∧ iter 149 704422340513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78269148946 ↔ P 704422340513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 148, value 2. -/
theorem cell18_meet : iter 148 78269148946 = iter 148 704422340513 := by
  decide +kernel
/-- Cell 28 at j = 259: u = 409824419 + 259*452984832 = 117732895907, B = 67814148042514, arrivals 168/268. -/
theorem cell28_arrivals :
    iter 168 67814148042514 = 1 ∧ iter 268 610327332382625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67814148042514 ↔ P 610327332382625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 267, value 2. -/
theorem cell28_meet : iter 267 67814148042514 = iter 267 610327332382625 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 259: [1, 2, 4, 5, 6, 10, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 597394 ≠ iter k 5376545 ∧
    iter k 1197586 ≠ iter k 10778273 ∧
    iter k 4784914 ≠ iter k 43064225 ∧
    iter k 9549586 ≠ iter k 85946273 ∧
    iter k 19152658 ≠ iter k 172373921 ∧
    iter k 305622802 ≠ iter k 2750605217 ∧
    iter k 1226338066 ≠ iter k 11037042593 ∧
    iter k 2446094098 ≠ iter k 22014846881 ∧
    iter k 39236955922 ≠ iter k 353132603297 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ259

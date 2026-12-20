set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 960.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 960, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 960 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 960.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ960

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










/-- Cell 0 at j = 960: u = 0 + 960*2 = 1920, B = 1106002, arrivals 155/125. -/
theorem cell0_arrivals :
    iter 155 1106002 = 1 ∧ iter 125 9954017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1106002 ↔ P 9954017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 154, value 2. -/
theorem cell0_meet : iter 154 1106002 = iter 154 9954017 := by
  decide +kernel
/-- Cell 1 at j = 960: u = 1 + 960*4 = 3841, B = 2212498, arrivals 53/99. -/
theorem cell1_arrivals :
    iter 53 2212498 = 1 ∧ iter 99 19912481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2212498 ↔ P 19912481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 98, value 2. -/
theorem cell1_meet : iter 98 2212498 = iter 98 19912481 := by
  decide +kernel
/-- Cell 2 at j = 960: u = 7 + 960*8 = 7687, B = 4427794, arrivals 92/73. -/
theorem cell2_arrivals :
    iter 92 4427794 = 1 ∧ iter 73 39850145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4427794 ↔ P 39850145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4427794 ≠ iter k 39850145 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 960: u = 11 + 960*16 = 15371, B = 8853778, arrivals 96/74. -/
theorem cell3_arrivals :
    iter 96 8853778 = 1 ∧ iter 74 79684001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8853778 ↔ P 79684001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 95, value 2. -/
theorem cell3_meet : iter 95 8853778 = iter 95 79684001 := by
  decide +kernel
/-- Cell 4 at j = 960: u = 19 + 960*32 = 30739, B = 17705746, arrivals 102/186. -/
theorem cell4_arrivals :
    iter 102 17705746 = 1 ∧ iter 186 159351713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17705746 ↔ P 159351713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 185, value 2. -/
theorem cell4_meet : iter 185 17705746 = iter 185 159351713 := by
  decide +kernel
/-- Cell 5 at j = 960: u = 3 + 960*64 = 61443, B = 35391250, arrivals 168/168. -/
theorem cell5_arrivals :
    iter 168 35391250 = 1 ∧ iter 168 318521249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35391250 ↔ P 318521249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 3986012. -/
theorem cell5_meet : iter 19 35391250 = iter 19 318521249 := by
  decide +kernel
/-- Cell 6 at j = 960: u = 99 + 960*128 = 122979, B = 70835986, arrivals 188/180. -/
theorem cell6_arrivals :
    iter 188 70835986 = 1 ∧ iter 180 637523873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70835986 ↔ P 637523873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 187, value 2. -/
theorem cell6_meet : iter 187 70835986 = iter 187 637523873 := by
  decide +kernel
/-- Cell 7 at j = 960: u = 35 + 960*256 = 245795, B = 141578002, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 141578002 = 1 ∧ iter 162 1274202017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141578002 ↔ P 1274202017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 14173787. -/
theorem cell7_meet : iter 16 141578002 = iter 16 1274202017 := by
  decide +kernel
/-- Cell 8 at j = 960: u = 419 + 960*512 = 491939, B = 283356946, arrivals 79/79. -/
theorem cell8_arrivals :
    iter 79 283356946 = 1 ∧ iter 79 2550212513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283356946 ↔ P 2550212513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 21275768. -/
theorem cell8_meet : iter 18 283356946 = iter 18 2550212513 := by
  decide +kernel
/-- Cell 9 at j = 960: u = 675 + 960*1024 = 983715, B = 566619922, arrivals 80/102. -/
theorem cell9_arrivals :
    iter 80 566619922 = 1 ∧ iter 102 5099579297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566619922 ↔ P 5099579297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 101, value 2. -/
theorem cell9_meet : iter 101 566619922 = iter 101 5099579297 := by
  decide +kernel
/-- Cell 10 at j = 960: u = 163 + 960*2048 = 1966243, B = 1132556050, arrivals 173/230. -/
theorem cell10_arrivals :
    iter 173 1132556050 = 1 ∧ iter 230 10193004449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1132556050 ↔ P 10193004449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1132556050 ≠ iter k 10193004449 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 960: u = 1187 + 960*4096 = 3933347, B = 2265607954, arrivals 166/136. -/
theorem cell11_arrivals :
    iter 166 2265607954 = 1 ∧ iter 136 20390471585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2265607954 ↔ P 20390471585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 165, value 2. -/
theorem cell11_meet : iter 165 2265607954 = iter 165 20390471585 := by
  decide +kernel
/-- Cell 12 at j = 960: u = 7331 + 960*8192 = 7871651, B = 4534071058, arrivals 83/105. -/
theorem cell12_arrivals :
    iter 83 4534071058 = 1 ∧ iter 105 40806639521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4534071058 ↔ P 40806639521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 104, value 2. -/
theorem cell12_meet : iter 104 4534071058 = iter 104 40806639521 := by
  decide +kernel
/-- Cell 13 at j = 960: u = 3235 + 960*16384 = 15731875, B = 9061560082, arrivals 168/190. -/
theorem cell13_arrivals :
    iter 168 9061560082 = 1 ∧ iter 190 81554040737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9061560082 ↔ P 81554040737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 189, value 2. -/
theorem cell13_meet : iter 189 9061560082 = iter 189 81554040737 := by
  decide +kernel
/-- Cell 14 at j = 960: u = 11427 + 960*32768 = 31468707, B = 18125975314, arrivals 123/188. -/
theorem cell14_arrivals :
    iter 123 18125975314 = 1 ∧ iter 188 163133777825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18125975314 ↔ P 163133777825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 18125975314 ≠ iter k 163133777825 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 960: u = 27811 + 960*131072 = 125856931, B = 72493592338, arrivals 236/236. -/
theorem cell16_arrivals :
    iter 236 72493592338 = 1 ∧ iter 236 652442331041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72493592338 ↔ P 652442331041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 66, value 1820540. -/
theorem cell16_meet : iter 66 72493592338 = iter 66 652442331041 := by
  decide +kernel
/-- Cell 17 at j = 960: u = 224419 + 960*262144 = 251882659, B = 145084411666, arrivals 145/218. -/
theorem cell17_arrivals :
    iter 145 145084411666 = 1 ∧ iter 218 1305759704993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145084411666 ↔ P 1305759704993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 145084411666 ≠ iter k 1305759704993 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 960: u = 93347 + 960*524288 = 503409827, B = 289964060434, arrivals 173/200. -/
theorem cell18_arrivals :
    iter 173 289964060434 = 1 ∧ iter 200 2609676543905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289964060434 ↔ P 2609676543905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 289964060434 ≠ iter k 2609676543905 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 960: u = 409824419 + 960*452984832 = 435275263139, B = 250718551568146, arrivals 316/308. -/
theorem cell28_arrivals :
    iter 316 250718551568146 = 1 ∧ iter 308 2256466964113313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250718551568146 ↔ P 2256466964113313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 315, value 2. -/
theorem cell28_meet : iter 315 250718551568146 = iter 315 2256466964113313 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 960: [2, 10, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4427794 ≠ iter k 39850145 ∧
    iter k 1132556050 ≠ iter k 10193004449 ∧
    iter k 18125975314 ≠ iter k 163133777825 ∧
    iter k 145084411666 ≠ iter k 1305759704993 ∧
    iter k 289964060434 ≠ iter k 2609676543905 :=
  ⟨cell2_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ960

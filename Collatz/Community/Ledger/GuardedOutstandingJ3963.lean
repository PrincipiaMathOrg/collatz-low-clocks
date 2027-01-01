set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3963.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3963, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3963 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3963.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3963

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










/-- Cell 0 at j = 3963: u = 0 + 3963*2 = 7926, B = 4565458, arrivals 46/57. -/
theorem cell0_arrivals :
    iter 46 4565458 = 1 ∧ iter 57 41089121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4565458 ↔ P 41089121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4565458 ≠ iter k 41089121 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3963: u = 1 + 3963*4 = 15853, B = 9131410, arrivals 90/147. -/
theorem cell1_arrivals :
    iter 90 9131410 = 1 ∧ iter 147 82182689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9131410 ↔ P 82182689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9131410 ≠ iter k 82182689 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3963: u = 7 + 3963*8 = 31711, B = 18265618, arrivals 110/175. -/
theorem cell2_arrivals :
    iter 110 18265618 = 1 ∧ iter 175 164390561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18265618 ↔ P 164390561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18265618 ≠ iter k 164390561 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3963: u = 11 + 3963*16 = 63419, B = 36529426, arrivals 130/160. -/
theorem cell3_arrivals :
    iter 130 36529426 = 1 ∧ iter 160 328764833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36529426 ↔ P 328764833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 36529426 = iter 159 328764833 := by
  decide +kernel
/-- Cell 4 at j = 3963: u = 19 + 3963*32 = 126835, B = 73057042, arrivals 188/131. -/
theorem cell4_arrivals :
    iter 188 73057042 = 1 ∧ iter 131 657513377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73057042 ↔ P 657513377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 73057042 ≠ iter k 657513377 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3963: u = 3 + 3963*64 = 253635, B = 146093842, arrivals 178/86. -/
theorem cell5_arrivals :
    iter 178 146093842 = 1 ∧ iter 86 1314844577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146093842 ↔ P 1314844577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 177, value 2. -/
theorem cell5_meet : iter 177 146093842 = iter 177 1314844577 := by
  decide +kernel
/-- Cell 6 at j = 3963: u = 99 + 3963*128 = 507363, B = 292241170, arrivals 133/133. -/
theorem cell6_arrivals :
    iter 133 292241170 = 1 ∧ iter 133 2630170529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292241170 ↔ P 2630170529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 106, value 629. -/
theorem cell6_meet : iter 106 292241170 = iter 106 2630170529 := by
  decide +kernel
/-- Cell 7 at j = 3963: u = 35 + 3963*256 = 1014563, B = 584388370, arrivals 321/321. -/
theorem cell7_arrivals :
    iter 321 584388370 = 1 ∧ iter 321 5259495329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584388370 ↔ P 5259495329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 444271007. -/
theorem cell7_meet : iter 21 584388370 = iter 21 5259495329 := by
  decide +kernel
/-- Cell 8 at j = 3963: u = 419 + 3963*512 = 2029475, B = 1168977682, arrivals 154/119. -/
theorem cell8_arrivals :
    iter 154 1168977682 = 1 ∧ iter 119 10520799137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1168977682 ↔ P 10520799137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1168977682 ≠ iter k 10520799137 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3963: u = 675 + 3963*1024 = 4058787, B = 2337861394, arrivals 155/155. -/
theorem cell9_arrivals :
    iter 155 2337861394 = 1 ∧ iter 155 21040752545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2337861394 ↔ P 21040752545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 44, value 463367. -/
theorem cell9_meet : iter 44 2337861394 = iter 44 21040752545 := by
  decide +kernel
/-- Cell 10 at j = 3963: u = 163 + 3963*2048 = 8116387, B = 4675038994, arrivals 83/240. -/
theorem cell10_arrivals :
    iter 83 4675038994 = 1 ∧ iter 240 42075350945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4675038994 ↔ P 42075350945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4675038994 ≠ iter k 42075350945 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3963: u = 1187 + 3963*4096 = 16233635, B = 9350573842, arrivals 122/195. -/
theorem cell11_arrivals :
    iter 122 9350573842 = 1 ∧ iter 195 84155164577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9350573842 ↔ P 84155164577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9350573842 ≠ iter k 84155164577 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3963: u = 7331 + 3963*8192 = 32472227, B = 18704002834, arrivals 280/177. -/
theorem cell12_arrivals :
    iter 280 18704002834 = 1 ∧ iter 177 168336025505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18704002834 ↔ P 168336025505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18704002834 ≠ iter k 168336025505 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3963: u = 3235 + 3963*16384 = 64933027, B = 37401423634, arrivals 197/178. -/
theorem cell13_arrivals :
    iter 197 37401423634 = 1 ∧ iter 178 336612812705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37401423634 ↔ P 336612812705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37401423634 ≠ iter k 336612812705 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3963: u = 11427 + 3963*32768 = 129871011, B = 74805702418, arrivals 125/225. -/
theorem cell14_arrivals :
    iter 125 74805702418 = 1 ∧ iter 225 673251321761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74805702418 ↔ P 673251321761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 224, value 2. -/
theorem cell14_meet : iter 224 74805702418 = iter 224 673251321761 := by
  decide +kernel
/-- Cell 16 at j = 3963: u = 27811 + 3963*131072 = 519466147, B = 299212500754, arrivals 200/200. -/
theorem cell16_arrivals :
    iter 200 299212500754 = 1 ∧ iter 200 2692912506785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299212500754 ↔ P 2692912506785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 592372532. -/
theorem cell16_meet : iter 28 299212500754 = iter 28 2692912506785 := by
  decide +kernel
/-- Cell 17 at j = 3963: u = 224419 + 3963*262144 = 1039101091, B = 598522228498, arrivals 258/128. -/
theorem cell17_arrivals :
    iter 258 598522228498 = 1 ∧ iter 128 5386700056481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598522228498 ↔ P 5386700056481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 257, value 2. -/
theorem cell17_meet : iter 257 598522228498 = iter 257 5386700056481 := by
  decide +kernel
/-- Cell 18 at j = 3963: u = 93347 + 3963*524288 = 2077846691, B = 1196839694098, arrivals 126/183. -/
theorem cell18_arrivals :
    iter 126 1196839694098 = 1 ∧ iter 183 10771557246881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1196839694098 ↔ P 10771557246881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1196839694098 ≠ iter k 10771557246881 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3963: u = 409824419 + 3963*452984832 = 1795588713635, B = 1034259099053842, arrivals 272/272. -/
theorem cell28_arrivals :
    iter 272 1034259099053842 = 1 ∧ iter 272 9308331891484577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1034259099053842 ↔ P 9308331891484577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 66, value 25973458832. -/
theorem cell28_meet : iter 66 1034259099053842 = iter 66 9308331891484577 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3963: [0, 1, 2, 4, 8, 10, 11, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4565458 ≠ iter k 41089121 ∧
    iter k 9131410 ≠ iter k 82182689 ∧
    iter k 18265618 ≠ iter k 164390561 ∧
    iter k 73057042 ≠ iter k 657513377 ∧
    iter k 1168977682 ≠ iter k 10520799137 ∧
    iter k 4675038994 ≠ iter k 42075350945 ∧
    iter k 9350573842 ≠ iter k 84155164577 ∧
    iter k 18704002834 ≠ iter k 168336025505 ∧
    iter k 37401423634 ≠ iter k 336612812705 ∧
    iter k 1196839694098 ≠ iter k 10771557246881 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3963

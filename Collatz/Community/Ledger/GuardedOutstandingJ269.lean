set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 269.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 269, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 269 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 269.  For the 13 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ269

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










/-- Cell 0 at j = 269: u = 0 + 269*2 = 538, B = 309970, arrivals 74/93. -/
theorem cell0_arrivals :
    iter 74 309970 = 1 ∧ iter 93 2789729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309970 ↔ P 2789729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 309970 ≠ iter k 2789729 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 269: u = 1 + 269*4 = 1077, B = 620434, arrivals 113/170. -/
theorem cell1_arrivals :
    iter 113 620434 = 1 ∧ iter 170 5583905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 620434 ↔ P 5583905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 620434 ≠ iter k 5583905 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 269: u = 7 + 269*8 = 2159, B = 1243666, arrivals 76/125. -/
theorem cell2_arrivals :
    iter 76 1243666 = 1 ∧ iter 125 11192993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1243666 ↔ P 11192993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1243666 ≠ iter k 11192993 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 269: u = 11 + 269*16 = 4315, B = 2485522, arrivals 58/115. -/
theorem cell3_arrivals :
    iter 58 2485522 = 1 ∧ iter 115 22369697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2485522 ↔ P 22369697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2485522 ≠ iter k 22369697 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 269: u = 19 + 269*32 = 8627, B = 4969234, arrivals 181/124. -/
theorem cell4_arrivals :
    iter 181 4969234 = 1 ∧ iter 124 44723105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4969234 ↔ P 44723105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 4969234 ≠ iter k 44723105 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 269: u = 3 + 269*64 = 17219, B = 9918226, arrivals 174/109. -/
theorem cell5_arrivals :
    iter 174 9918226 = 1 ∧ iter 109 89264033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9918226 ↔ P 89264033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 9918226 ≠ iter k 89264033 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 269: u = 99 + 269*128 = 34531, B = 19889938, arrivals 99/80. -/
theorem cell6_arrivals :
    iter 99 19889938 = 1 ∧ iter 80 179009441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19889938 ↔ P 179009441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 19889938 ≠ iter k 179009441 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 269: u = 35 + 269*256 = 68899, B = 39685906, arrivals 111/165. -/
theorem cell7_arrivals :
    iter 111 39685906 = 1 ∧ iter 165 357173153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39685906 ↔ P 357173153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 164, value 2. -/
theorem cell7_meet : iter 164 39685906 = iter 164 357173153 := by
  decide +kernel
/-- Cell 8 at j = 269: u = 419 + 269*512 = 138147, B = 79572754, arrivals 55/204. -/
theorem cell8_arrivals :
    iter 55 79572754 = 1 ∧ iter 204 716154785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79572754 ↔ P 716154785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 79572754 ≠ iter k 716154785 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 269: u = 675 + 269*1024 = 276131, B = 159051538, arrivals 102/129. -/
theorem cell9_arrivals :
    iter 102 159051538 = 1 ∧ iter 129 1431463841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159051538 ↔ P 1431463841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 159051538 ≠ iter k 1431463841 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 269: u = 163 + 269*2048 = 551075, B = 317419282, arrivals 179/149. -/
theorem cell10_arrivals :
    iter 179 317419282 = 1 ∧ iter 149 2856773537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317419282 ↔ P 2856773537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 178, value 2. -/
theorem cell10_meet : iter 178 317419282 = iter 178 2856773537 := by
  decide +kernel
/-- Cell 11 at j = 269: u = 1187 + 269*4096 = 1103011, B = 635334418, arrivals 245/188. -/
theorem cell11_arrivals :
    iter 245 635334418 = 1 ∧ iter 188 5718009761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 635334418 ↔ P 5718009761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 635334418 ≠ iter k 5718009761 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 269: u = 7331 + 269*8192 = 2210979, B = 1273523986, arrivals 105/135. -/
theorem cell12_arrivals :
    iter 105 1273523986 = 1 ∧ iter 135 11461715873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1273523986 ↔ P 11461715873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 134, value 2. -/
theorem cell12_meet : iter 134 1273523986 = iter 134 11461715873 := by
  decide +kernel
/-- Cell 13 at j = 269: u = 3235 + 269*16384 = 4410531, B = 2540465938, arrivals 117/144. -/
theorem cell13_arrivals :
    iter 117 2540465938 = 1 ∧ iter 144 22864193441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2540465938 ↔ P 22864193441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2540465938 ≠ iter k 22864193441 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 269: u = 11427 + 269*32768 = 8826019, B = 5083787026, arrivals 172/134. -/
theorem cell14_arrivals :
    iter 172 5083787026 = 1 ∧ iter 134 45754083233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5083787026 ↔ P 45754083233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 171, value 2. -/
theorem cell14_meet : iter 171 5083787026 = iter 171 45754083233 := by
  decide +kernel
/-- Cell 16 at j = 269: u = 27811 + 269*131072 = 35286179, B = 20324839186, arrivals 120/185. -/
theorem cell16_arrivals :
    iter 120 20324839186 = 1 ∧ iter 185 182923552673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20324839186 ↔ P 182923552673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 20324839186 ≠ iter k 182923552673 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 269: u = 224419 + 269*262144 = 70741155, B = 40746905362, arrivals 140/110. -/
theorem cell17_arrivals :
    iter 140 40746905362 = 1 ∧ iter 110 366722148257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40746905362 ↔ P 366722148257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 139, value 2. -/
theorem cell17_meet : iter 139 40746905362 = iter 139 366722148257 := by
  decide +kernel
/-- Cell 18 at j = 269: u = 93347 + 269*524288 = 141126819, B = 81289047826, arrivals 111/168. -/
theorem cell18_arrivals :
    iter 111 81289047826 = 1 ∧ iter 168 731601430433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81289047826 ↔ P 731601430433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 81289047826 ≠ iter k 731601430433 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 269: u = 409824419 + 269*452984832 = 122262744227, B = 70423340674834, arrivals 265/279. -/
theorem cell28_arrivals :
    iter 265 70423340674834 = 1 ∧ iter 279 633810066073505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70423340674834 ↔ P 633810066073505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 278, value 2. -/
theorem cell28_meet : iter 278 70423340674834 = iter 278 633810066073505 := by
  decide +kernel
/-- The 13 opposite-parity cells at j = 269: [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 309970 ≠ iter k 2789729 ∧
    iter k 620434 ≠ iter k 5583905 ∧
    iter k 1243666 ≠ iter k 11192993 ∧
    iter k 2485522 ≠ iter k 22369697 ∧
    iter k 4969234 ≠ iter k 44723105 ∧
    iter k 9918226 ≠ iter k 89264033 ∧
    iter k 19889938 ≠ iter k 179009441 ∧
    iter k 79572754 ≠ iter k 716154785 ∧
    iter k 159051538 ≠ iter k 1431463841 ∧
    iter k 635334418 ≠ iter k 5718009761 ∧
    iter k 2540465938 ≠ iter k 22864193441 ∧
    iter k 20324839186 ≠ iter k 182923552673 ∧
    iter k 81289047826 ≠ iter k 731601430433 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ269

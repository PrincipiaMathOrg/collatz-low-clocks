set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2027.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2027, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2027 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2027.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2027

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










/-- Cell 0 at j = 2027: u = 0 + 2027*2 = 4054, B = 2335186, arrivals 126/126. -/
theorem cell0_arrivals :
    iter 126 2335186 = 1 ∧ iter 126 21016673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2335186 ↔ P 21016673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 29, value 187238. -/
theorem cell0_meet : iter 29 2335186 = iter 29 21016673 := by
  decide +kernel
/-- Cell 1 at j = 2027: u = 1 + 2027*4 = 8109, B = 4670866, arrivals 54/146. -/
theorem cell1_arrivals :
    iter 54 4670866 = 1 ∧ iter 146 42037793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4670866 ↔ P 42037793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 145, value 2. -/
theorem cell1_meet : iter 145 4670866 = iter 145 42037793 := by
  decide +kernel
/-- Cell 2 at j = 2027: u = 7 + 2027*8 = 16223, B = 9344530, arrivals 147/128. -/
theorem cell2_arrivals :
    iter 147 9344530 = 1 ∧ iter 128 84100769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9344530 ↔ P 84100769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9344530 ≠ iter k 84100769 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2027: u = 11 + 2027*16 = 32443, B = 18687250, arrivals 83/129. -/
theorem cell3_arrivals :
    iter 83 18687250 = 1 ∧ iter 129 168185249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18687250 ↔ P 168185249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 128, value 2. -/
theorem cell3_meet : iter 128 18687250 = iter 128 168185249 := by
  decide +kernel
/-- Cell 4 at j = 2027: u = 19 + 2027*32 = 64883, B = 37372690, arrivals 130/130. -/
theorem cell4_arrivals :
    iter 130 37372690 = 1 ∧ iter 130 336354209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37372690 ↔ P 336354209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 124, value 20. -/
theorem cell4_meet : iter 124 37372690 = iter 124 336354209 := by
  decide +kernel
/-- Cell 5 at j = 2027: u = 3 + 2027*64 = 129731, B = 74725138, arrivals 280/107. -/
theorem cell5_arrivals :
    iter 280 74725138 = 1 ∧ iter 107 672526241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74725138 ↔ P 672526241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 74725138 ≠ iter k 672526241 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2027: u = 99 + 2027*128 = 259555, B = 149503762, arrivals 170/197. -/
theorem cell6_arrivals :
    iter 170 149503762 = 1 ∧ iter 197 1345533857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149503762 ↔ P 1345533857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 149503762 ≠ iter k 1345533857 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2027: u = 35 + 2027*256 = 518947, B = 298913554, arrivals 179/179. -/
theorem cell7_arrivals :
    iter 179 298913554 = 1 ∧ iter 179 2690221985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298913554 ↔ P 2690221985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 151495859. -/
theorem cell7_meet : iter 20 298913554 = iter 20 2690221985 := by
  decide +kernel
/-- Cell 8 at j = 2027: u = 419 + 2027*512 = 1038243, B = 598028050, arrivals 126/126. -/
theorem cell8_arrivals :
    iter 126 598028050 = 1 ∧ iter 126 5382252449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598028050 ↔ P 5382252449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 31, value 11987588. -/
theorem cell8_meet : iter 31 598028050 = iter 31 5382252449 := by
  decide +kernel
/-- Cell 9 at j = 2027: u = 675 + 2027*1024 = 2076323, B = 1195962130, arrivals 111/89. -/
theorem cell9_arrivals :
    iter 111 1195962130 = 1 ∧ iter 89 10763659169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1195962130 ↔ P 10763659169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 110, value 2. -/
theorem cell9_meet : iter 110 1195962130 = iter 110 10763659169 := by
  decide +kernel
/-- Cell 10 at j = 2027: u = 163 + 2027*2048 = 4151459, B = 2391240466, arrivals 193/128. -/
theorem cell10_arrivals :
    iter 193 2391240466 = 1 ∧ iter 128 21521164193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2391240466 ↔ P 21521164193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2391240466 ≠ iter k 21521164193 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2027: u = 1187 + 2027*4096 = 8303779, B = 4782976786, arrivals 156/148. -/
theorem cell11_arrivals :
    iter 156 4782976786 = 1 ∧ iter 148 43046791073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4782976786 ↔ P 43046791073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 155, value 2. -/
theorem cell11_meet : iter 155 4782976786 = iter 155 43046791073 := by
  decide +kernel
/-- Cell 12 at j = 2027: u = 7331 + 2027*8192 = 16612515, B = 9568808722, arrivals 198/157. -/
theorem cell12_arrivals :
    iter 198 9568808722 = 1 ∧ iter 157 86119278497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9568808722 ↔ P 86119278497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9568808722 ≠ iter k 86119278497 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2027: u = 3235 + 2027*16384 = 33213603, B = 19131035410, arrivals 158/147. -/
theorem cell13_arrivals :
    iter 158 19131035410 = 1 ∧ iter 147 172179318689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19131035410 ↔ P 172179318689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19131035410 ≠ iter k 172179318689 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2027: u = 11427 + 2027*32768 = 66432163, B = 38264925970, arrivals 178/200. -/
theorem cell14_arrivals :
    iter 178 38264925970 = 1 ∧ iter 200 344384333729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38264925970 ↔ P 344384333729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 199, value 2. -/
theorem cell14_meet : iter 199 38264925970 = iter 199 344384333729 := by
  decide +kernel
/-- Cell 16 at j = 2027: u = 27811 + 2027*131072 = 265710755, B = 153049394962, arrivals 161/199. -/
theorem cell16_arrivals :
    iter 161 153049394962 = 1 ∧ iter 199 1377444554657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153049394962 ↔ P 1377444554657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 198, value 2. -/
theorem cell16_meet : iter 198 153049394962 = iter 198 1377444554657 := by
  decide +kernel
/-- Cell 17 at j = 2027: u = 224419 + 2027*262144 = 531590307, B = 306196016914, arrivals 219/219. -/
theorem cell17_arrivals :
    iter 219 306196016914 = 1 ∧ iter 219 2755764152225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306196016914 ↔ P 2755764152225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 126, value 111233. -/
theorem cell17_meet : iter 126 306196016914 = iter 126 2755764152225 := by
  decide +kernel
/-- Cell 18 at j = 2027: u = 93347 + 2027*524288 = 1062825123, B = 612187270930, arrivals 163/120. -/
theorem cell18_arrivals :
    iter 163 612187270930 = 1 ∧ iter 120 5509685438369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612187270930 ↔ P 5509685438369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 612187270930 ≠ iter k 5509685438369 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2027: u = 409824419 + 2027*452984832 = 918610078883, B = 529119405436690, arrivals 209/176. -/
theorem cell28_arrivals :
    iter 209 529119405436690 = 1 ∧ iter 176 4762074648930209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529119405436690 ↔ P 4762074648930209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 529119405436690 ≠ iter k 4762074648930209 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2027: [2, 5, 6, 10, 12, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9344530 ≠ iter k 84100769 ∧
    iter k 74725138 ≠ iter k 672526241 ∧
    iter k 149503762 ≠ iter k 1345533857 ∧
    iter k 2391240466 ≠ iter k 21521164193 ∧
    iter k 9568808722 ≠ iter k 86119278497 ∧
    iter k 19131035410 ≠ iter k 172179318689 ∧
    iter k 612187270930 ≠ iter k 5509685438369 ∧
    iter k 529119405436690 ≠ iter k 4762074648930209 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2027

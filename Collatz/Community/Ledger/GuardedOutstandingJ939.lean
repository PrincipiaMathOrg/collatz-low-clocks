set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 939.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 939, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 939 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 939.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ939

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










/-- Cell 0 at j = 939: u = 0 + 939*2 = 1878, B = 1081810, arrivals 163/163. -/
theorem cell0_arrivals :
    iter 163 1081810 = 1 ∧ iter 163 9736289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1081810 ↔ P 9736289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 72, value 25067. -/
theorem cell0_meet : iter 72 1081810 = iter 72 9736289 := by
  decide +kernel
/-- Cell 1 at j = 939: u = 1 + 939*4 = 3757, B = 2164114, arrivals 137/118. -/
theorem cell1_arrivals :
    iter 137 2164114 = 1 ∧ iter 118 19477025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2164114 ↔ P 19477025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2164114 ≠ iter k 19477025 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 939: u = 7 + 939*8 = 7519, B = 4331026, arrivals 84/84. -/
theorem cell2_arrivals :
    iter 84 4331026 = 1 ∧ iter 84 38979233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4331026 ↔ P 38979233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 54, value 5501. -/
theorem cell2_meet : iter 54 4331026 = iter 54 38979233 := by
  decide +kernel
/-- Cell 3 at j = 939: u = 11 + 939*16 = 15035, B = 8660242, arrivals 139/120. -/
theorem cell3_arrivals :
    iter 139 8660242 = 1 ∧ iter 120 77942177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8660242 ↔ P 77942177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8660242 ≠ iter k 77942177 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 939: u = 19 + 939*32 = 30067, B = 17318674, arrivals 86/121. -/
theorem cell4_arrivals :
    iter 86 17318674 = 1 ∧ iter 121 155868065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17318674 ↔ P 155868065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 17318674 ≠ iter k 155868065 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 939: u = 3 + 939*64 = 60099, B = 34617106, arrivals 168/225. -/
theorem cell5_arrivals :
    iter 168 34617106 = 1 ∧ iter 225 311553953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34617106 ↔ P 311553953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 34617106 ≠ iter k 311553953 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 939: u = 99 + 939*128 = 120291, B = 69287698, arrivals 142/142. -/
theorem cell6_arrivals :
    iter 142 69287698 = 1 ∧ iter 142 623589281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69287698 ↔ P 623589281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 76, value 47. -/
theorem cell6_meet : iter 76 69287698 = iter 76 623589281 := by
  decide +kernel
/-- Cell 7 at j = 939: u = 35 + 939*256 = 240419, B = 138481426, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 138481426 = 1 ∧ iter 116 1246332833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138481426 ↔ P 1246332833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 70185386. -/
theorem cell7_meet : iter 20 138481426 = iter 20 1246332833 := by
  decide +kernel
/-- Cell 8 at j = 939: u = 419 + 939*512 = 481187, B = 277163794, arrivals 144/155. -/
theorem cell8_arrivals :
    iter 144 277163794 = 1 ∧ iter 155 2494474145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277163794 ↔ P 2494474145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 277163794 ≠ iter k 2494474145 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 939: u = 675 + 939*1024 = 962211, B = 554233618, arrivals 140/164. -/
theorem cell9_arrivals :
    iter 140 554233618 = 1 ∧ iter 164 4988102561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554233618 ↔ P 4988102561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 163, value 2. -/
theorem cell9_meet : iter 163 554233618 = iter 163 4988102561 := by
  decide +kernel
/-- Cell 10 at j = 939: u = 163 + 939*2048 = 1923235, B = 1107783442, arrivals 127/127. -/
theorem cell10_arrivals :
    iter 127 1107783442 = 1 ∧ iter 127 9970050977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1107783442 ↔ P 9970050977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 42, value 292754. -/
theorem cell10_meet : iter 42 1107783442 = iter 42 9970050977 := by
  decide +kernel
/-- Cell 11 at j = 939: u = 1187 + 939*4096 = 3847331, B = 2216062738, arrivals 142/109. -/
theorem cell11_arrivals :
    iter 142 2216062738 = 1 ∧ iter 109 19944564641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2216062738 ↔ P 19944564641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2216062738 ≠ iter k 19944564641 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 939: u = 7331 + 939*8192 = 7699619, B = 4434980626, arrivals 94/186. -/
theorem cell12_arrivals :
    iter 94 4434980626 = 1 ∧ iter 186 39914825633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4434980626 ↔ P 39914825633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 185, value 2. -/
theorem cell12_meet : iter 185 4434980626 = iter 185 39914825633 := by
  decide +kernel
/-- Cell 13 at j = 939: u = 3235 + 939*16384 = 15387811, B = 8863379218, arrivals 111/233. -/
theorem cell13_arrivals :
    iter 111 8863379218 = 1 ∧ iter 233 79770412961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8863379218 ↔ P 79770412961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 232, value 2. -/
theorem cell13_meet : iter 232 8863379218 = iter 232 79770412961 := by
  decide +kernel
/-- Cell 14 at j = 939: u = 11427 + 939*32768 = 30780579, B = 17729613586, arrivals 169/234. -/
theorem cell14_arrivals :
    iter 169 17729613586 = 1 ∧ iter 234 159566522273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17729613586 ↔ P 159566522273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 17729613586 ≠ iter k 159566522273 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 939: u = 27811 + 939*131072 = 123104419, B = 70908145426, arrivals 198/152. -/
theorem cell16_arrivals :
    iter 198 70908145426 = 1 ∧ iter 152 638173308833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70908145426 ↔ P 638173308833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 197, value 2. -/
theorem cell16_meet : iter 197 70908145426 = iter 197 638173308833 := by
  decide +kernel
/-- Cell 17 at j = 939: u = 224419 + 939*262144 = 246377635, B = 141913517842, arrivals 148/115. -/
theorem cell17_arrivals :
    iter 148 141913517842 = 1 ∧ iter 115 1277221660577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141913517842 ↔ P 1277221660577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 141913517842 ≠ iter k 1277221660577 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 939: u = 93347 + 939*524288 = 492399779, B = 283622272786, arrivals 173/181. -/
theorem cell18_arrivals :
    iter 173 283622272786 = 1 ∧ iter 181 2552600455073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283622272786 ↔ P 2552600455073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 180, value 2. -/
theorem cell18_meet : iter 180 283622272786 = iter 180 2552600455073 := by
  decide +kernel
/-- Cell 28 at j = 939: u = 409824419 + 939*452984832 = 425762581667, B = 245239247040274, arrivals 216/216. -/
theorem cell28_arrivals :
    iter 216 245239247040274 = 1 ∧ iter 216 2207153223362465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245239247040274 ↔ P 2207153223362465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 57607824305. -/
theorem cell28_meet : iter 39 245239247040274 = iter 39 2207153223362465 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 939: [1, 3, 4, 5, 8, 11, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2164114 ≠ iter k 19477025 ∧
    iter k 8660242 ≠ iter k 77942177 ∧
    iter k 17318674 ≠ iter k 155868065 ∧
    iter k 34617106 ≠ iter k 311553953 ∧
    iter k 277163794 ≠ iter k 2494474145 ∧
    iter k 2216062738 ≠ iter k 19944564641 ∧
    iter k 17729613586 ≠ iter k 159566522273 ∧
    iter k 141913517842 ≠ iter k 1277221660577 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ939

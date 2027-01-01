set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1523.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1523, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1523 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1523.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1523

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










/-- Cell 0 at j = 1523: u = 0 + 1523*2 = 3046, B = 1754578, arrivals 86/154. -/
theorem cell0_arrivals :
    iter 86 1754578 = 1 ∧ iter 154 15791201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1754578 ↔ P 15791201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 153, value 2. -/
theorem cell0_meet : iter 153 1754578 = iter 153 15791201 := by
  decide +kernel
/-- Cell 1 at j = 1523: u = 1 + 1523*4 = 6093, B = 3509650, arrivals 117/117. -/
theorem cell1_arrivals :
    iter 117 3509650 = 1 ∧ iter 117 31586849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3509650 ↔ P 31586849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 34, value 8795. -/
theorem cell1_meet : iter 34 3509650 = iter 34 31586849 := by
  decide +kernel
/-- Cell 2 at j = 1523: u = 7 + 1523*8 = 12191, B = 7022098, arrivals 88/88. -/
theorem cell2_arrivals :
    iter 88 7022098 = 1 ∧ iter 88 63198881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7022098 ↔ P 63198881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 42, value 50105. -/
theorem cell2_meet : iter 42 7022098 = iter 42 63198881 := by
  decide +kernel
/-- Cell 3 at j = 1523: u = 11 + 1523*16 = 24379, B = 14042386, arrivals 62/135. -/
theorem cell3_arrivals :
    iter 62 14042386 = 1 ∧ iter 135 126381473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14042386 ↔ P 126381473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14042386 ≠ iter k 126381473 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1523: u = 19 + 1523*32 = 48755, B = 28082962, arrivals 136/193. -/
theorem cell4_arrivals :
    iter 136 28082962 = 1 ∧ iter 193 252746657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28082962 ↔ P 252746657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 28082962 ≠ iter k 252746657 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1523: u = 3 + 1523*64 = 97475, B = 56145682, arrivals 91/129. -/
theorem cell5_arrivals :
    iter 91 56145682 = 1 ∧ iter 129 505311137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56145682 ↔ P 505311137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 128, value 2. -/
theorem cell5_meet : iter 128 56145682 = iter 128 505311137 := by
  decide +kernel
/-- Cell 6 at j = 1523: u = 99 + 1523*128 = 195043, B = 112344850, arrivals 106/92. -/
theorem cell6_arrivals :
    iter 106 112344850 = 1 ∧ iter 92 1011103649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112344850 ↔ P 1011103649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 105, value 2. -/
theorem cell6_meet : iter 105 112344850 = iter 105 1011103649 := by
  decide +kernel
/-- Cell 7 at j = 1523: u = 35 + 1523*256 = 389923, B = 224595730, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 224595730 = 1 ∧ iter 107 2021361569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224595730 ↔ P 2021361569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 75886652. -/
theorem cell7_meet : iter 19 224595730 = iter 19 2021361569 := by
  decide +kernel
/-- Cell 8 at j = 1523: u = 419 + 1523*512 = 780195, B = 449392402, arrivals 67/108. -/
theorem cell8_arrivals :
    iter 67 449392402 = 1 ∧ iter 108 4044531617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449392402 ↔ P 4044531617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 449392402 ≠ iter k 4044531617 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1523: u = 675 + 1523*1024 = 1560227, B = 898690834, arrivals 98/198. -/
theorem cell9_arrivals :
    iter 98 898690834 = 1 ∧ iter 198 8088217505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 898690834 ↔ P 8088217505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 197, value 2. -/
theorem cell9_meet : iter 197 898690834 = iter 197 8088217505 := by
  decide +kernel
/-- Cell 10 at j = 1523: u = 163 + 1523*2048 = 3119267, B = 1796697874, arrivals 96/96. -/
theorem cell10_arrivals :
    iter 96 1796697874 = 1 ∧ iter 96 16170280865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1796697874 ↔ P 16170280865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 56, value 63380. -/
theorem cell10_meet : iter 56 1796697874 = iter 56 16170280865 := by
  decide +kernel
/-- Cell 11 at j = 1523: u = 1187 + 1523*4096 = 6239395, B = 3593891602, arrivals 135/100. -/
theorem cell11_arrivals :
    iter 135 3593891602 = 1 ∧ iter 100 32345024417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3593891602 ↔ P 32345024417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3593891602 ≠ iter k 32345024417 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1523: u = 7331 + 1523*8192 = 12483747, B = 7190638354, arrivals 98/166. -/
theorem cell12_arrivals :
    iter 98 7190638354 = 1 ∧ iter 166 64715745185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7190638354 ↔ P 64715745185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 7190638354 = iter 165 64715745185 := by
  decide +kernel
/-- Cell 13 at j = 1523: u = 3235 + 1523*16384 = 24956067, B = 14374694674, arrivals 305/183. -/
theorem cell13_arrivals :
    iter 305 14374694674 = 1 ∧ iter 183 129372252065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14374694674 ↔ P 129372252065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 304, value 2. -/
theorem cell13_meet : iter 304 14374694674 = iter 304 129372252065 := by
  decide +kernel
/-- Cell 14 at j = 1523: u = 11427 + 1523*32768 = 49917091, B = 28752244498, arrivals 230/230. -/
theorem cell14_arrivals :
    iter 230 28752244498 = 1 ∧ iter 230 258770200481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28752244498 ↔ P 258770200481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 98, value 195398. -/
theorem cell14_meet : iter 98 28752244498 = iter 98 258770200481 := by
  decide +kernel
/-- Cell 16 at j = 1523: u = 27811 + 1523*131072 = 199650467, B = 114998669074, arrivals 102/102. -/
theorem cell16_arrivals :
    iter 102 114998669074 = 1 ∧ iter 102 1034988021665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114998669074 ↔ P 1034988021665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 91171289. -/
theorem cell16_meet : iter 42 114998669074 = iter 42 1034988021665 := by
  decide +kernel
/-- Cell 17 at j = 1523: u = 224419 + 1523*262144 = 399469731, B = 230094565138, arrivals 171/233. -/
theorem cell17_arrivals :
    iter 171 230094565138 = 1 ∧ iter 233 2070851086241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230094565138 ↔ P 2070851086241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 232, value 2. -/
theorem cell17_meet : iter 232 230094565138 = iter 232 2070851086241 := by
  decide +kernel
/-- Cell 18 at j = 1523: u = 93347 + 1523*524288 = 798583971, B = 459984367378, arrivals 104/118. -/
theorem cell18_arrivals :
    iter 104 459984367378 = 1 ∧ iter 118 4139859306401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459984367378 ↔ P 4139859306401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 117, value 2. -/
theorem cell18_meet : iter 117 459984367378 = iter 117 4139859306401 := by
  decide +kernel
/-- Cell 28 at j = 1523: u = 409824419 + 1523*452984832 = 690305723555, B = 397616096767762, arrivals 231/231. -/
theorem cell28_arrivals :
    iter 231 397616096767762 = 1 ∧ iter 231 3578544870909857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397616096767762 ↔ P 3578544870909857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 93, value 355837799. -/
theorem cell28_meet : iter 93 397616096767762 = iter 93 3578544870909857 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1523: [3, 4, 8, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14042386 ≠ iter k 126381473 ∧
    iter k 28082962 ≠ iter k 252746657 ∧
    iter k 449392402 ≠ iter k 4044531617 ∧
    iter k 3593891602 ≠ iter k 32345024417 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ1523

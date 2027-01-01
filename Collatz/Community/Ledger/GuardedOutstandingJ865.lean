set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 865.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 865, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 865 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 865.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ865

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










/-- Cell 0 at j = 865: u = 0 + 865*2 = 1730, B = 996562, arrivals 63/223. -/
theorem cell0_arrivals :
    iter 63 996562 = 1 ∧ iter 223 8969057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 996562 ↔ P 8969057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 222, value 2. -/
theorem cell0_meet : iter 222 996562 = iter 222 8969057 := by
  decide +kernel
/-- Cell 1 at j = 865: u = 1 + 865*4 = 3461, B = 1993618, arrivals 64/113. -/
theorem cell1_arrivals :
    iter 64 1993618 = 1 ∧ iter 113 17942561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1993618 ↔ P 17942561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1993618 ≠ iter k 17942561 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 865: u = 7 + 865*8 = 6927, B = 3990034, arrivals 79/206. -/
theorem cell2_arrivals :
    iter 79 3990034 = 1 ∧ iter 206 35910305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3990034 ↔ P 35910305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3990034 ≠ iter k 35910305 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 865: u = 11 + 865*16 = 13851, B = 7978258, arrivals 58/150. -/
theorem cell3_arrivals :
    iter 58 7978258 = 1 ∧ iter 150 71804321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7978258 ↔ P 71804321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 149, value 2. -/
theorem cell3_meet : iter 149 7978258 = iter 149 71804321 := by
  decide +kernel
/-- Cell 4 at j = 865: u = 19 + 865*32 = 27699, B = 15954706, arrivals 86/86. -/
theorem cell4_arrivals :
    iter 86 15954706 = 1 ∧ iter 86 143592353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15954706 ↔ P 143592353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 37, value 44975. -/
theorem cell4_meet : iter 37 15954706 = iter 37 143592353 := by
  decide +kernel
/-- Cell 5 at j = 865: u = 3 + 865*64 = 55363, B = 31889170, arrivals 171/209. -/
theorem cell5_arrivals :
    iter 171 31889170 = 1 ∧ iter 209 287002529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31889170 ↔ P 287002529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 208, value 2. -/
theorem cell5_meet : iter 208 31889170 = iter 208 287002529 := by
  decide +kernel
/-- Cell 6 at j = 865: u = 99 + 865*128 = 110819, B = 63831826, arrivals 83/83. -/
theorem cell6_arrivals :
    iter 83 63831826 = 1 ∧ iter 83 574486433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63831826 ↔ P 574486433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 2021960. -/
theorem cell6_meet : iter 24 63831826 = iter 24 574486433 := by
  decide +kernel
/-- Cell 7 at j = 865: u = 35 + 865*256 = 221475, B = 127569682, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 127569682 = 1 ∧ iter 146 1148127137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127569682 ↔ P 1148127137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 19157060. -/
theorem cell7_meet : iter 17 127569682 = iter 17 1148127137 := by
  decide +kernel
/-- Cell 8 at j = 865: u = 419 + 865*512 = 443299, B = 255340306, arrivals 120/147. -/
theorem cell8_arrivals :
    iter 120 255340306 = 1 ∧ iter 147 2298062753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255340306 ↔ P 2298062753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 255340306 ≠ iter k 2298062753 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 865: u = 675 + 865*1024 = 886435, B = 510586642, arrivals 91/91. -/
theorem cell9_arrivals :
    iter 91 510586642 = 1 ∧ iter 91 4595279777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510586642 ↔ P 4595279777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 32347046. -/
theorem cell9_meet : iter 23 510586642 = iter 23 4595279777 := by
  decide +kernel
/-- Cell 10 at j = 865: u = 163 + 865*2048 = 1771683, B = 1020489490, arrivals 176/119. -/
theorem cell10_arrivals :
    iter 176 1020489490 = 1 ∧ iter 119 9184405409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1020489490 ↔ P 9184405409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1020489490 ≠ iter k 9184405409 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 865: u = 1187 + 865*4096 = 3544227, B = 2041474834, arrivals 150/150. -/
theorem cell11_arrivals :
    iter 150 2041474834 = 1 ∧ iter 150 18373273505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2041474834 ↔ P 18373273505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 82, value 415739. -/
theorem cell11_meet : iter 82 2041474834 = iter 82 18373273505 := by
  decide +kernel
/-- Cell 12 at j = 865: u = 7331 + 865*8192 = 7093411, B = 4085804818, arrivals 121/170. -/
theorem cell12_arrivals :
    iter 121 4085804818 = 1 ∧ iter 170 36772243361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4085804818 ↔ P 36772243361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4085804818 ≠ iter k 36772243361 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 865: u = 3235 + 865*16384 = 14175395, B = 8165027602, arrivals 198/198. -/
theorem cell13_arrivals :
    iter 198 8165027602 = 1 ∧ iter 198 73485248417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8165027602 ↔ P 73485248417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 40, value 77679101. -/
theorem cell13_meet : iter 40 8165027602 = iter 40 73485248417 := by
  decide +kernel
/-- Cell 14 at j = 865: u = 11427 + 865*32768 = 28355747, B = 16332910354, arrivals 180/175. -/
theorem cell14_arrivals :
    iter 180 16332910354 = 1 ∧ iter 175 146996193185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16332910354 ↔ P 146996193185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 16332910354 ≠ iter k 146996193185 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 865: u = 27811 + 865*131072 = 113405091, B = 65321332498, arrivals 201/239. -/
theorem cell16_arrivals :
    iter 201 65321332498 = 1 ∧ iter 239 587891992481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65321332498 ↔ P 587891992481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 238, value 2. -/
theorem cell16_meet : iter 238 65321332498 = iter 238 587891992481 := by
  decide +kernel
/-- Cell 17 at j = 865: u = 224419 + 865*262144 = 226978979, B = 130739891986, arrivals 156/110. -/
theorem cell17_arrivals :
    iter 156 130739891986 = 1 ∧ iter 110 1176659027873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130739891986 ↔ P 1176659027873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 155, value 2. -/
theorem cell17_meet : iter 155 130739891986 = iter 155 1176659027873 := by
  decide +kernel
/-- Cell 18 at j = 865: u = 93347 + 865*524288 = 453602467, B = 261275021074, arrivals 203/249. -/
theorem cell18_arrivals :
    iter 203 261275021074 = 1 ∧ iter 249 2351475189665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261275021074 ↔ P 2351475189665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 248, value 2. -/
theorem cell18_meet : iter 248 261275021074 = iter 248 2351475189665 := by
  decide +kernel
/-- Cell 28 at j = 865: u = 409824419 + 865*452984832 = 392241704099, B = 225931221561106, arrivals 184/135. -/
theorem cell28_arrivals :
    iter 184 225931221561106 = 1 ∧ iter 135 2033380994049953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225931221561106 ↔ P 2033380994049953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 225931221561106 ≠ iter k 2033380994049953 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 865: [1, 2, 8, 10, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1993618 ≠ iter k 17942561 ∧
    iter k 3990034 ≠ iter k 35910305 ∧
    iter k 255340306 ≠ iter k 2298062753 ∧
    iter k 1020489490 ≠ iter k 9184405409 ∧
    iter k 4085804818 ≠ iter k 36772243361 ∧
    iter k 16332910354 ≠ iter k 146996193185 ∧
    iter k 225931221561106 ≠ iter k 2033380994049953 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ865

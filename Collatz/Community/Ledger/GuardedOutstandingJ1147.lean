set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1147.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1147, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1147 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1147.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1147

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










/-- Cell 0 at j = 1147: u = 0 + 1147*2 = 2294, B = 1321426, arrivals 49/141. -/
theorem cell0_arrivals :
    iter 49 1321426 = 1 ∧ iter 141 11892833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1321426 ↔ P 11892833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 140, value 2. -/
theorem cell0_meet : iter 140 1321426 = iter 140 11892833 := by
  decide +kernel
/-- Cell 1 at j = 1147: u = 1 + 1147*4 = 4589, B = 2643346, arrivals 85/142. -/
theorem cell1_arrivals :
    iter 85 2643346 = 1 ∧ iter 142 23790113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2643346 ↔ P 23790113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2643346 ≠ iter k 23790113 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1147: u = 7 + 1147*8 = 9183, B = 5289490, arrivals 124/113. -/
theorem cell2_arrivals :
    iter 124 5289490 = 1 ∧ iter 113 47605409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5289490 ↔ P 47605409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5289490 ≠ iter k 47605409 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1147: u = 11 + 1147*16 = 18363, B = 10577170, arrivals 87/133. -/
theorem cell3_arrivals :
    iter 87 10577170 = 1 ∧ iter 133 95194529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10577170 ↔ P 95194529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 132, value 2. -/
theorem cell3_meet : iter 132 10577170 = iter 132 95194529 := by
  decide +kernel
/-- Cell 4 at j = 1147: u = 19 + 1147*32 = 36723, B = 21152530, arrivals 88/137. -/
theorem cell4_arrivals :
    iter 88 21152530 = 1 ∧ iter 137 190372769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21152530 ↔ P 190372769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 21152530 ≠ iter k 190372769 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1147: u = 3 + 1147*64 = 73411, B = 42284818, arrivals 119/192. -/
theorem cell5_arrivals :
    iter 119 42284818 = 1 ∧ iter 192 380563361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42284818 ↔ P 380563361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 42284818 ≠ iter k 380563361 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1147: u = 99 + 1147*128 = 146915, B = 84623122, arrivals 174/90. -/
theorem cell6_arrivals :
    iter 174 84623122 = 1 ∧ iter 90 761608097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84623122 ↔ P 761608097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 173, value 2. -/
theorem cell6_meet : iter 173 84623122 = iter 173 761608097 := by
  decide +kernel
/-- Cell 7 at j = 1147: u = 35 + 1147*256 = 293667, B = 169152274, arrivals 259/259. -/
theorem cell7_arrivals :
    iter 259 169152274 = 1 ∧ iter 259 1522370465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169152274 ↔ P 1522370465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 128595053. -/
theorem cell7_meet : iter 21 169152274 = iter 21 1522370465 := by
  decide +kernel
/-- Cell 8 at j = 1147: u = 419 + 1147*512 = 587683, B = 338505490, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 338505490 = 1 ∧ iter 149 3046549409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338505490 ↔ P 3046549409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 72, value 1196. -/
theorem cell8_meet : iter 72 338505490 = iter 72 3046549409 := by
  decide +kernel
/-- Cell 9 at j = 1147: u = 675 + 1147*1024 = 1175203, B = 676917010, arrivals 93/150. -/
theorem cell9_arrivals :
    iter 93 676917010 = 1 ∧ iter 150 6092253089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 676917010 ↔ P 6092253089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 676917010 ≠ iter k 6092253089 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1147: u = 163 + 1147*2048 = 2349219, B = 1353150226, arrivals 94/94. -/
theorem cell10_arrivals :
    iter 94 1353150226 = 1 ∧ iter 94 12178352033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1353150226 ↔ P 12178352033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 36, value 847631. -/
theorem cell10_meet : iter 36 1353150226 = iter 36 12178352033 := by
  decide +kernel
/-- Cell 11 at j = 1147: u = 1187 + 1147*4096 = 4699299, B = 2706796306, arrivals 141/125. -/
theorem cell11_arrivals :
    iter 141 2706796306 = 1 ∧ iter 125 24361166753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2706796306 ↔ P 24361166753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 140, value 2. -/
theorem cell11_meet : iter 140 2706796306 = iter 140 24361166753 := by
  decide +kernel
/-- Cell 12 at j = 1147: u = 7331 + 1147*8192 = 9403555, B = 5416447762, arrivals 180/126. -/
theorem cell12_arrivals :
    iter 180 5416447762 = 1 ∧ iter 126 48748029857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5416447762 ↔ P 48748029857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 179, value 2. -/
theorem cell12_meet : iter 179 5416447762 = iter 179 48748029857 := by
  decide +kernel
/-- Cell 13 at j = 1147: u = 3235 + 1147*16384 = 18795683, B = 10826313490, arrivals 143/162. -/
theorem cell13_arrivals :
    iter 143 10826313490 = 1 ∧ iter 162 97436821409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10826313490 ↔ P 97436821409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10826313490 ≠ iter k 97436821409 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1147: u = 11427 + 1147*32768 = 37596323, B = 21655482130, arrivals 239/163. -/
theorem cell14_arrivals :
    iter 239 21655482130 = 1 ∧ iter 163 194899339169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21655482130 ↔ P 194899339169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 238, value 2. -/
theorem cell14_meet : iter 238 21655482130 = iter 238 194899339169 := by
  decide +kernel
/-- Cell 16 at j = 1147: u = 27811 + 1147*131072 = 150367395, B = 86611619602, arrivals 187/187. -/
theorem cell16_arrivals :
    iter 187 86611619602 = 1 ∧ iter 187 779504576417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86611619602 ↔ P 779504576417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 171471260. -/
theorem cell16_meet : iter 28 86611619602 = iter 28 779504576417 := by
  decide +kernel
/-- Cell 17 at j = 1147: u = 224419 + 1147*262144 = 300903587, B = 173320466194, arrivals 158/204. -/
theorem cell17_arrivals :
    iter 158 173320466194 = 1 ∧ iter 204 1559884195745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173320466194 ↔ P 1559884195745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 173320466194 = iter 203 1559884195745 := by
  decide +kernel
/-- Cell 18 at j = 1147: u = 93347 + 1147*524288 = 601451683, B = 346436169490, arrivals 159/178. -/
theorem cell18_arrivals :
    iter 159 346436169490 = 1 ∧ iter 178 3117925525409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346436169490 ↔ P 3117925525409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 346436169490 ≠ iter k 3117925525409 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1147: u = 409824419 + 1147*452984832 = 519983426723, B = 299510453792530, arrivals 256/202. -/
theorem cell28_arrivals :
    iter 256 299510453792530 = 1 ∧ iter 202 2695594084132769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299510453792530 ↔ P 2695594084132769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 255, value 2. -/
theorem cell28_meet : iter 255 299510453792530 = iter 255 2695594084132769 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1147: [1, 2, 4, 5, 9, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2643346 ≠ iter k 23790113 ∧
    iter k 5289490 ≠ iter k 47605409 ∧
    iter k 21152530 ≠ iter k 190372769 ∧
    iter k 42284818 ≠ iter k 380563361 ∧
    iter k 676917010 ≠ iter k 6092253089 ∧
    iter k 10826313490 ≠ iter k 97436821409 ∧
    iter k 346436169490 ≠ iter k 3117925525409 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1147

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4083.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4083, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4083 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4083.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4083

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










/-- Cell 0 at j = 4083: u = 0 + 4083*2 = 8166, B = 4703698, arrivals 100/89. -/
theorem cell0_arrivals :
    iter 100 4703698 = 1 ∧ iter 89 42333281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4703698 ↔ P 42333281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4703698 ≠ iter k 42333281 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4083: u = 1 + 4083*4 = 16333, B = 9407890, arrivals 174/139. -/
theorem cell1_arrivals :
    iter 174 9407890 = 1 ∧ iter 139 84671009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9407890 ↔ P 84671009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9407890 ≠ iter k 84671009 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4083: u = 7 + 4083*8 = 32671, B = 18818578, arrivals 118/118. -/
theorem cell2_arrivals :
    iter 118 18818578 = 1 ∧ iter 118 169367201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18818578 ↔ P 169367201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 76, value 1010. -/
theorem cell2_meet : iter 76 18818578 = iter 76 169367201 := by
  decide +kernel
/-- Cell 3 at j = 4083: u = 11 + 4083*16 = 65339, B = 37635346, arrivals 92/176. -/
theorem cell3_arrivals :
    iter 92 37635346 = 1 ∧ iter 176 338718113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37635346 ↔ P 338718113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 175, value 2. -/
theorem cell3_meet : iter 175 37635346 = iter 175 338718113 := by
  decide +kernel
/-- Cell 4 at j = 4083: u = 19 + 4083*32 = 130675, B = 75268882, arrivals 93/261. -/
theorem cell4_arrivals :
    iter 93 75268882 = 1 ∧ iter 261 677419937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75268882 ↔ P 677419937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 260, value 2. -/
theorem cell4_meet : iter 260 75268882 = iter 260 677419937 := by
  decide +kernel
/-- Cell 5 at j = 4083: u = 3 + 4083*64 = 261315, B = 150517522, arrivals 94/132. -/
theorem cell5_arrivals :
    iter 94 150517522 = 1 ∧ iter 132 1354657697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150517522 ↔ P 1354657697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 131, value 2. -/
theorem cell5_meet : iter 131 150517522 = iter 131 1354657697 := by
  decide +kernel
/-- Cell 6 at j = 4083: u = 99 + 4083*128 = 522723, B = 301088530, arrivals 122/122. -/
theorem cell6_arrivals :
    iter 122 301088530 = 1 ∧ iter 122 2709796769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301088530 ↔ P 2709796769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 69, value 8507. -/
theorem cell6_meet : iter 69 301088530 = iter 69 2709796769 := by
  decide +kernel
/-- Cell 7 at j = 4083: u = 35 + 4083*256 = 1045283, B = 602083090, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 602083090 = 1 ∧ iter 126 5418747809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602083090 ↔ P 5418747809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 203432492. -/
theorem cell7_meet : iter 19 602083090 = iter 19 5418747809 := by
  decide +kernel
/-- Cell 8 at j = 4083: u = 419 + 4083*512 = 2090915, B = 1204367122, arrivals 97/146. -/
theorem cell8_arrivals :
    iter 97 1204367122 = 1 ∧ iter 146 10839304097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1204367122 ↔ P 10839304097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1204367122 ≠ iter k 10839304097 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4083: u = 675 + 4083*1024 = 4181667, B = 2408640274, arrivals 109/98. -/
theorem cell9_arrivals :
    iter 109 2408640274 = 1 ∧ iter 98 21677762465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2408640274 ↔ P 21677762465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2408640274 ≠ iter k 21677762465 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4083: u = 163 + 4083*2048 = 8362147, B = 4816596754, arrivals 126/332. -/
theorem cell10_arrivals :
    iter 126 4816596754 = 1 ∧ iter 332 43349370785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4816596754 ↔ P 43349370785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 331, value 2. -/
theorem cell10_meet : iter 331 4816596754 = iter 331 43349370785 := by
  decide +kernel
/-- Cell 11 at j = 4083: u = 1187 + 4083*4096 = 16725155, B = 9633689362, arrivals 114/157. -/
theorem cell11_arrivals :
    iter 114 9633689362 = 1 ∧ iter 157 86703204257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9633689362 ↔ P 86703204257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9633689362 ≠ iter k 86703204257 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4083: u = 7331 + 4083*8192 = 33455267, B = 19270233874, arrivals 212/131. -/
theorem cell12_arrivals :
    iter 212 19270233874 = 1 ∧ iter 131 173432104865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19270233874 ↔ P 173432104865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19270233874 ≠ iter k 173432104865 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4083: u = 3235 + 4083*16384 = 66899107, B = 38533885714, arrivals 186/251. -/
theorem cell13_arrivals :
    iter 186 38533885714 = 1 ∧ iter 251 346804971425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38533885714 ↔ P 346804971425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38533885714 ≠ iter k 346804971425 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4083: u = 11427 + 4083*32768 = 133803171, B = 77070626578, arrivals 187/149. -/
theorem cell14_arrivals :
    iter 187 77070626578 = 1 ∧ iter 149 693635639201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77070626578 ↔ P 693635639201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 186, value 2. -/
theorem cell14_meet : iter 186 77070626578 = iter 186 693635639201 := by
  decide +kernel
/-- Cell 16 at j = 4083: u = 27811 + 4083*131072 = 535194787, B = 308272197394, arrivals 246/246. -/
theorem cell16_arrivals :
    iter 246 308272197394 = 1 ∧ iter 246 2774449776545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308272197394 ↔ P 2774449776545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 63, value 185800142. -/
theorem cell16_meet : iter 63 308272197394 = iter 63 2774449776545 := by
  decide +kernel
/-- Cell 17 at j = 4083: u = 224419 + 4083*262144 = 1070558371, B = 616641621778, arrivals 155/190. -/
theorem cell17_arrivals :
    iter 155 616641621778 = 1 ∧ iter 190 5549774596001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616641621778 ↔ P 5549774596001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 616641621778 ≠ iter k 5549774596001 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4083: u = 93347 + 4083*524288 = 2140761251, B = 1233078480658, arrivals 218/229. -/
theorem cell18_arrivals :
    iter 218 1233078480658 = 1 ∧ iter 229 11097706325921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1233078480658 ↔ P 11097706325921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1233078480658 ≠ iter k 11097706325921 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4083: u = 409824419 + 4083*452984832 = 1849946893475, B = 1065569410641682, arrivals 161/280. -/
theorem cell28_arrivals :
    iter 161 1065569410641682 = 1 ∧ iter 280 9590124695775137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1065569410641682 ↔ P 9590124695775137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1065569410641682 ≠ iter k 9590124695775137 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 4083: [0, 1, 8, 9, 11, 12, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4703698 ≠ iter k 42333281 ∧
    iter k 9407890 ≠ iter k 84671009 ∧
    iter k 1204367122 ≠ iter k 10839304097 ∧
    iter k 2408640274 ≠ iter k 21677762465 ∧
    iter k 9633689362 ≠ iter k 86703204257 ∧
    iter k 19270233874 ≠ iter k 173432104865 ∧
    iter k 38533885714 ≠ iter k 346804971425 ∧
    iter k 616641621778 ≠ iter k 5549774596001 ∧
    iter k 1233078480658 ≠ iter k 11097706325921 ∧
    iter k 1065569410641682 ≠ iter k 9590124695775137 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4083

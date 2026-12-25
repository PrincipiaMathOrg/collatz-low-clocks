set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 233.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 233, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 233 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 233.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ233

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










/-- Cell 0 at j = 233: u = 0 + 233*2 = 466, B = 268498, arrivals 80/96. -/
theorem cell0_arrivals :
    iter 80 268498 = 1 ∧ iter 96 2416481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268498 ↔ P 2416481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 95, value 2. -/
theorem cell0_meet : iter 95 268498 = iter 95 2416481 := by
  decide +kernel
/-- Cell 1 at j = 233: u = 1 + 233*4 = 933, B = 537490, arrivals 127/154. -/
theorem cell1_arrivals :
    iter 127 537490 = 1 ∧ iter 154 4837409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537490 ↔ P 4837409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 537490 ≠ iter k 4837409 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 233: u = 7 + 233*8 = 1871, B = 1077778, arrivals 136/201. -/
theorem cell2_arrivals :
    iter 136 1077778 = 1 ∧ iter 201 9700001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1077778 ↔ P 9700001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1077778 ≠ iter k 9700001 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 233: u = 11 + 233*16 = 3739, B = 2153746, arrivals 53/137. -/
theorem cell3_arrivals :
    iter 53 2153746 = 1 ∧ iter 137 19383713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2153746 ↔ P 19383713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 136, value 2. -/
theorem cell3_meet : iter 136 2153746 = iter 136 19383713 := by
  decide +kernel
/-- Cell 4 at j = 233: u = 19 + 233*32 = 7475, B = 4305682, arrivals 157/157. -/
theorem cell4_arrivals :
    iter 157 4305682 = 1 ∧ iter 157 38751137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4305682 ↔ P 38751137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 61, value 10388. -/
theorem cell4_meet : iter 61 4305682 = iter 61 38751137 := by
  decide +kernel
/-- Cell 5 at j = 233: u = 3 + 233*64 = 14915, B = 8591122, arrivals 158/104. -/
theorem cell5_arrivals :
    iter 158 8591122 = 1 ∧ iter 104 77320097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8591122 ↔ P 77320097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 157, value 2. -/
theorem cell5_meet : iter 157 8591122 = iter 157 77320097 := by
  decide +kernel
/-- Cell 6 at j = 233: u = 99 + 233*128 = 29923, B = 17235730, arrivals 243/83. -/
theorem cell6_arrivals :
    iter 243 17235730 = 1 ∧ iter 83 155121569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17235730 ↔ P 155121569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 242, value 2. -/
theorem cell6_meet : iter 242 17235730 = iter 242 155121569 := by
  decide +kernel
/-- Cell 7 at j = 233: u = 35 + 233*256 = 59683, B = 34377490, arrivals 95/95. -/
theorem cell7_arrivals :
    iter 95 34377490 = 1 ∧ iter 95 309397409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34377490 ↔ P 309397409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 5162447. -/
theorem cell7_meet : iter 17 34377490 = iter 17 309397409 := by
  decide +kernel
/-- Cell 8 at j = 233: u = 419 + 233*512 = 119715, B = 68955922, arrivals 123/123. -/
theorem cell8_arrivals :
    iter 123 68955922 = 1 ∧ iter 123 620603297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68955922 ↔ P 620603297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 3883151. -/
theorem cell8_meet : iter 20 68955922 = iter 20 620603297 := by
  decide +kernel
/-- Cell 9 at j = 233: u = 675 + 233*1024 = 239267, B = 137817874, arrivals 124/124. -/
theorem cell9_arrivals :
    iter 124 137817874 = 1 ∧ iter 124 1240360865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137817874 ↔ P 1240360865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 3880505. -/
theorem cell9_meet : iter 21 137817874 = iter 21 1240360865 := by
  decide +kernel
/-- Cell 10 at j = 233: u = 163 + 233*2048 = 477347, B = 274951954, arrivals 90/90. -/
theorem cell10_arrivals :
    iter 90 274951954 = 1 ∧ iter 90 2474567585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274951954 ↔ P 2474567585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 32, value 918578. -/
theorem cell10_meet : iter 32 274951954 = iter 32 2474567585 := by
  decide +kernel
/-- Cell 11 at j = 233: u = 1187 + 233*4096 = 955555, B = 550399762, arrivals 137/183. -/
theorem cell11_arrivals :
    iter 137 550399762 = 1 ∧ iter 183 4953597857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550399762 ↔ P 4953597857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 182, value 2. -/
theorem cell11_meet : iter 182 550399762 = iter 182 4953597857 := by
  decide +kernel
/-- Cell 12 at j = 233: u = 7331 + 233*8192 = 1916067, B = 1103654674, arrivals 165/127. -/
theorem cell12_arrivals :
    iter 165 1103654674 = 1 ∧ iter 127 9932892065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1103654674 ↔ P 9932892065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 164, value 2. -/
theorem cell12_meet : iter 164 1103654674 = iter 164 9932892065 := by
  decide +kernel
/-- Cell 13 at j = 233: u = 3235 + 233*16384 = 3820707, B = 2200727314, arrivals 166/166. -/
theorem cell13_arrivals :
    iter 166 2200727314 = 1 ∧ iter 166 19806545825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2200727314 ↔ P 19806545825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 120, value 5690. -/
theorem cell13_meet : iter 120 2200727314 = iter 120 19806545825 := by
  decide +kernel
/-- Cell 14 at j = 233: u = 11427 + 233*32768 = 7646371, B = 4404309778, arrivals 102/129. -/
theorem cell14_arrivals :
    iter 102 4404309778 = 1 ∧ iter 129 39638788001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4404309778 ↔ P 39638788001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 4404309778 ≠ iter k 39638788001 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 233: u = 27811 + 233*131072 = 30567587, B = 17606930194, arrivals 150/150. -/
theorem cell16_arrivals :
    iter 150 17606930194 = 1 ∧ iter 150 158462371745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17606930194 ↔ P 158462371745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 86, value 74702. -/
theorem cell16_meet : iter 86 17606930194 = iter 86 158462371745 := by
  decide +kernel
/-- Cell 17 at j = 233: u = 224419 + 233*262144 = 61303971, B = 35311087378, arrivals 170/146. -/
theorem cell17_arrivals :
    iter 170 35311087378 = 1 ∧ iter 146 317799786401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35311087378 ↔ P 317799786401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 169, value 2. -/
theorem cell17_meet : iter 169 35311087378 = iter 169 317799786401 := by
  decide +kernel
/-- Cell 18 at j = 233: u = 93347 + 233*524288 = 122252451, B = 70417411858, arrivals 179/179. -/
theorem cell18_arrivals :
    iter 179 70417411858 = 1 ∧ iter 179 633756706721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70417411858 ↔ P 633756706721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 99, value 26588. -/
theorem cell18_meet : iter 99 70417411858 = iter 99 633756706721 := by
  decide +kernel
/-- Cell 28 at j = 233: u = 409824419 + 233*452984832 = 105955290275, B = 61030247198482, arrivals 168/152. -/
theorem cell28_arrivals :
    iter 168 61030247198482 = 1 ∧ iter 152 549272224786337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61030247198482 ↔ P 549272224786337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 167, value 2. -/
theorem cell28_meet : iter 167 61030247198482 = iter 167 549272224786337 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 233: [1, 2, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 537490 ≠ iter k 4837409 ∧
    iter k 1077778 ≠ iter k 9700001 ∧
    iter k 4404309778 ≠ iter k 39638788001 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ233

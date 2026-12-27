set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 145.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 145, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 145 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 145.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ145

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










/-- Cell 0 at j = 145: u = 0 + 145*2 = 290, B = 167122, arrivals 62/146. -/
theorem cell0_arrivals :
    iter 62 167122 = 1 ∧ iter 146 1504097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167122 ↔ P 1504097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 167122 = iter 145 1504097 := by
  decide +kernel
/-- Cell 1 at j = 145: u = 1 + 145*4 = 581, B = 334738, arrivals 101/109. -/
theorem cell1_arrivals :
    iter 101 334738 = 1 ∧ iter 109 3012641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334738 ↔ P 3012641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 108, value 2. -/
theorem cell1_meet : iter 108 334738 = iter 108 3012641 := by
  decide +kernel
/-- Cell 2 at j = 145: u = 7 + 145*8 = 1167, B = 672274, arrivals 83/64. -/
theorem cell2_arrivals :
    iter 83 672274 = 1 ∧ iter 64 6050465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 672274 ↔ P 6050465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 672274 ≠ iter k 6050465 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 145: u = 11 + 145*16 = 2331, B = 1342738, arrivals 95/95. -/
theorem cell3_arrivals :
    iter 95 1342738 = 1 ∧ iter 95 12084641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1342738 ↔ P 12084641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 72, value 1154. -/
theorem cell3_meet : iter 72 1342738 = iter 72 12084641 := by
  decide +kernel
/-- Cell 4 at j = 145: u = 19 + 145*32 = 4659, B = 2683666, arrivals 66/177. -/
theorem cell4_arrivals :
    iter 66 2683666 = 1 ∧ iter 177 24152993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2683666 ↔ P 24152993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 2683666 ≠ iter k 24152993 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 145: u = 3 + 145*64 = 9283, B = 5347090, arrivals 97/124. -/
theorem cell5_arrivals :
    iter 97 5347090 = 1 ∧ iter 124 48123809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5347090 ↔ P 48123809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 5347090 ≠ iter k 48123809 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 145: u = 99 + 145*128 = 18659, B = 10747666, arrivals 144/144. -/
theorem cell6_arrivals :
    iter 144 10747666 = 1 ∧ iter 144 96728993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10747666 ↔ P 96728993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 907859. -/
theorem cell6_meet : iter 21 10747666 = iter 21 96728993 := by
  decide +kernel
/-- Cell 7 at j = 145: u = 35 + 145*256 = 37155, B = 21401362, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 21401362 = 1 ∧ iter 126 192612257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21401362 ↔ P 192612257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 3213830. -/
theorem cell7_meet : iter 17 21401362 = iter 17 192612257 := by
  decide +kernel
/-- Cell 8 at j = 145: u = 419 + 145*512 = 74659, B = 43003666, arrivals 135/97. -/
theorem cell8_arrivals :
    iter 135 43003666 = 1 ∧ iter 97 387032993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43003666 ↔ P 387032993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 134, value 2. -/
theorem cell8_meet : iter 134 43003666 = iter 134 387032993 := by
  decide +kernel
/-- Cell 9 at j = 145: u = 675 + 145*1024 = 149155, B = 85913362, arrivals 109/109. -/
theorem cell9_arrivals :
    iter 109 85913362 = 1 ∧ iter 109 773220257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85913362 ↔ P 773220257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 88, value 821. -/
theorem cell9_meet : iter 88 85913362 = iter 88 773220257 := by
  decide +kernel
/-- Cell 10 at j = 145: u = 163 + 145*2048 = 297123, B = 171142930, arrivals 140/86. -/
theorem cell10_arrivals :
    iter 140 171142930 = 1 ∧ iter 86 1540286369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171142930 ↔ P 1540286369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 139, value 2. -/
theorem cell10_meet : iter 139 171142930 = iter 139 1540286369 := by
  decide +kernel
/-- Cell 11 at j = 145: u = 1187 + 145*4096 = 595107, B = 342781714, arrivals 138/176. -/
theorem cell11_arrivals :
    iter 138 342781714 = 1 ∧ iter 176 3085035425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342781714 ↔ P 3085035425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 175, value 2. -/
theorem cell11_meet : iter 175 342781714 = iter 175 3085035425 := by
  decide +kernel
/-- Cell 12 at j = 145: u = 7331 + 145*8192 = 1195171, B = 688418578, arrivals 74/158. -/
theorem cell12_arrivals :
    iter 74 688418578 = 1 ∧ iter 158 6195767201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 688418578 ↔ P 6195767201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 688418578 = iter 157 6195767201 := by
  decide +kernel
/-- Cell 13 at j = 145: u = 3235 + 145*16384 = 2378915, B = 1370255122, arrivals 121/170. -/
theorem cell13_arrivals :
    iter 121 1370255122 = 1 ∧ iter 170 12332296097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1370255122 ↔ P 12332296097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1370255122 ≠ iter k 12332296097 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 145: u = 11427 + 145*32768 = 4762787, B = 2743365394, arrivals 179/179. -/
theorem cell14_arrivals :
    iter 179 2743365394 = 1 ∧ iter 179 24690288545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2743365394 ↔ P 24690288545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 48, value 2752670. -/
theorem cell14_meet : iter 48 2743365394 = iter 48 24690288545 := by
  decide +kernel
/-- Cell 16 at j = 145: u = 27811 + 145*131072 = 19033251, B = 10963152658, arrivals 108/108. -/
theorem cell16_arrivals :
    iter 108 10963152658 = 1 ∧ iter 108 98668373921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10963152658 ↔ P 98668373921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 48, value 11000333. -/
theorem cell16_meet : iter 48 10963152658 = iter 48 98668373921 := by
  decide +kernel
/-- Cell 17 at j = 145: u = 224419 + 145*262144 = 38235299, B = 22023532306, arrivals 144/136. -/
theorem cell17_arrivals :
    iter 144 22023532306 = 1 ∧ iter 136 198211790753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22023532306 ↔ P 198211790753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 143, value 2. -/
theorem cell17_meet : iter 143 22023532306 = iter 143 198211790753 := by
  decide +kernel
/-- Cell 18 at j = 145: u = 93347 + 145*524288 = 76115107, B = 43842301714, arrivals 202/202. -/
theorem cell18_arrivals :
    iter 202 43842301714 = 1 ∧ iter 202 394580715425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43842301714 ↔ P 394580715425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 72, value 464492. -/
theorem cell18_meet : iter 72 43842301714 = iter 72 394580715425 := by
  decide +kernel
/-- Cell 28 at j = 145: u = 409824419 + 145*452984832 = 66092625059, B = 38069352034066, arrivals 169/180. -/
theorem cell28_arrivals :
    iter 169 38069352034066 = 1 ∧ iter 180 342624168306593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38069352034066 ↔ P 342624168306593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 38069352034066 ≠ iter k 342624168306593 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 145: [2, 4, 5, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 672274 ≠ iter k 6050465 ∧
    iter k 2683666 ≠ iter k 24152993 ∧
    iter k 5347090 ≠ iter k 48123809 ∧
    iter k 1370255122 ≠ iter k 12332296097 ∧
    iter k 38069352034066 ≠ iter k 342624168306593 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ145

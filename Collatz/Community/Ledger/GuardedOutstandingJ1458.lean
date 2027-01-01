set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1458.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1458, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1458 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1458.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1458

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










/-- Cell 0 at j = 1458: u = 0 + 1458*2 = 2916, B = 1679698, arrivals 78/162. -/
theorem cell0_arrivals :
    iter 78 1679698 = 1 ∧ iter 162 15117281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1679698 ↔ P 15117281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 161, value 2. -/
theorem cell0_meet : iter 161 1679698 = iter 161 15117281 := by
  decide +kernel
/-- Cell 1 at j = 1458: u = 1 + 1458*4 = 5833, B = 3359890, arrivals 136/106. -/
theorem cell1_arrivals :
    iter 136 3359890 = 1 ∧ iter 106 30239009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3359890 ↔ P 30239009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 135, value 2. -/
theorem cell1_meet : iter 135 3359890 = iter 135 30239009 := by
  decide +kernel
/-- Cell 2 at j = 1458: u = 7 + 1458*8 = 11671, B = 6722578, arrivals 183/137. -/
theorem cell2_arrivals :
    iter 183 6722578 = 1 ∧ iter 137 60503201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6722578 ↔ P 60503201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 182, value 2. -/
theorem cell2_meet : iter 182 6722578 = iter 182 60503201 := by
  decide +kernel
/-- Cell 3 at j = 1458: u = 11 + 1458*16 = 23339, B = 13443346, arrivals 100/146. -/
theorem cell3_arrivals :
    iter 100 13443346 = 1 ∧ iter 146 120990113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13443346 ↔ P 120990113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 145, value 2. -/
theorem cell3_meet : iter 145 13443346 = iter 145 120990113 := by
  decide +kernel
/-- Cell 4 at j = 1458: u = 19 + 1458*32 = 46675, B = 26884882, arrivals 47/166. -/
theorem cell4_arrivals :
    iter 47 26884882 = 1 ∧ iter 166 241963937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26884882 ↔ P 241963937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 26884882 ≠ iter k 241963937 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1458: u = 3 + 1458*64 = 93315, B = 53749522, arrivals 102/113. -/
theorem cell5_arrivals :
    iter 102 53749522 = 1 ∧ iter 113 483745697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53749522 ↔ P 483745697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 53749522 ≠ iter k 483745697 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1458: u = 99 + 1458*128 = 186723, B = 107552530, arrivals 168/163. -/
theorem cell6_arrivals :
    iter 168 107552530 = 1 ∧ iter 163 967972769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107552530 ↔ P 967972769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 107552530 ≠ iter k 967972769 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1458: u = 35 + 1458*256 = 373283, B = 215011090, arrivals 85/66. -/
theorem cell7_arrivals :
    iter 85 215011090 = 1 ∧ iter 66 1935099809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215011090 ↔ P 1935099809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 215011090 ≠ iter k 1935099809 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1458: u = 419 + 1458*512 = 746915, B = 430223122, arrivals 170/170. -/
theorem cell8_arrivals :
    iter 170 430223122 = 1 ∧ iter 170 3872008097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430223122 ↔ P 3872008097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 72682130. -/
theorem cell8_meet : iter 20 430223122 = iter 20 3872008097 := by
  decide +kernel
/-- Cell 9 at j = 1458: u = 675 + 1458*1024 = 1493667, B = 860352274, arrivals 171/106. -/
theorem cell9_arrivals :
    iter 171 860352274 = 1 ∧ iter 106 7743170465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 860352274 ↔ P 7743170465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 860352274 ≠ iter k 7743170465 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1458: u = 163 + 1458*2048 = 2986147, B = 1720020754, arrivals 164/183. -/
theorem cell10_arrivals :
    iter 164 1720020754 = 1 ∧ iter 183 15480186785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1720020754 ↔ P 15480186785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1720020754 ≠ iter k 15480186785 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1458: u = 1187 + 1458*4096 = 5973155, B = 3440537362, arrivals 154/146. -/
theorem cell11_arrivals :
    iter 154 3440537362 = 1 ∧ iter 146 30964836257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3440537362 ↔ P 30964836257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 153, value 2. -/
theorem cell11_meet : iter 153 3440537362 = iter 153 30964836257 := by
  decide +kernel
/-- Cell 12 at j = 1458: u = 7331 + 1458*8192 = 11951267, B = 6883929874, arrivals 193/147. -/
theorem cell12_arrivals :
    iter 193 6883929874 = 1 ∧ iter 147 61955368865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6883929874 ↔ P 61955368865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 192, value 2. -/
theorem cell12_meet : iter 192 6883929874 = iter 192 61955368865 := by
  decide +kernel
/-- Cell 13 at j = 1458: u = 3235 + 1458*16384 = 23891107, B = 13761277714, arrivals 175/148. -/
theorem cell13_arrivals :
    iter 175 13761277714 = 1 ∧ iter 148 123851499425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13761277714 ↔ P 123851499425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13761277714 ≠ iter k 123851499425 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1458: u = 11427 + 1458*32768 = 47787171, B = 27525410578, arrivals 149/195. -/
theorem cell14_arrivals :
    iter 149 27525410578 = 1 ∧ iter 195 247728695201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27525410578 ↔ P 247728695201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 194, value 2. -/
theorem cell14_meet : iter 194 27525410578 = iter 194 247728695201 := by
  decide +kernel
/-- Cell 16 at j = 1458: u = 27811 + 1458*131072 = 191130787, B = 110091333394, arrivals 151/151. -/
theorem cell16_arrivals :
    iter 151 110091333394 = 1 ∧ iter 151 990822000545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110091333394 ↔ P 990822000545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 57, value 52427576. -/
theorem cell16_meet : iter 57 110091333394 = iter 57 990822000545 := by
  decide +kernel
/-- Cell 17 at j = 1458: u = 224419 + 1458*262144 = 382430371, B = 220279893778, arrivals 122/190. -/
theorem cell17_arrivals :
    iter 122 220279893778 = 1 ∧ iter 190 1982519044001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220279893778 ↔ P 1982519044001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 189, value 2. -/
theorem cell17_meet : iter 189 220279893778 = iter 189 1982519044001 := by
  decide +kernel
/-- Cell 18 at j = 1458: u = 93347 + 1458*524288 = 764505251, B = 440355024658, arrivals 175/175. -/
theorem cell18_arrivals :
    iter 175 440355024658 = 1 ∧ iter 175 3963195221921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440355024658 ↔ P 3963195221921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 63, value 88469462. -/
theorem cell18_meet : iter 63 440355024658 = iter 63 3963195221921 := by
  decide +kernel
/-- Cell 28 at j = 1458: u = 409824419 + 1458*452984832 = 660861709475, B = 380656344657682, arrivals 204/204. -/
theorem cell28_arrivals :
    iter 204 380656344657682 = 1 ∧ iter 204 3425907101919137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380656344657682 ↔ P 3425907101919137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 106, value 13862. -/
theorem cell28_meet : iter 106 380656344657682 = iter 106 3425907101919137 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1458: [4, 5, 6, 7, 9, 10, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 26884882 ≠ iter k 241963937 ∧
    iter k 53749522 ≠ iter k 483745697 ∧
    iter k 107552530 ≠ iter k 967972769 ∧
    iter k 215011090 ≠ iter k 1935099809 ∧
    iter k 860352274 ≠ iter k 7743170465 ∧
    iter k 1720020754 ≠ iter k 15480186785 ∧
    iter k 13761277714 ≠ iter k 123851499425 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1458

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3393.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3393, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3393 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3393.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3393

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










/-- Cell 0 at j = 3393: u = 0 + 3393*2 = 6786, B = 3908818, arrivals 141/84. -/
theorem cell0_arrivals :
    iter 141 3908818 = 1 ∧ iter 84 35179361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3908818 ↔ P 35179361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3908818 ≠ iter k 35179361 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3393: u = 1 + 3393*4 = 13573, B = 7818130, arrivals 123/150. -/
theorem cell1_arrivals :
    iter 123 7818130 = 1 ∧ iter 150 70363169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7818130 ↔ P 70363169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7818130 ≠ iter k 70363169 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3393: u = 7 + 3393*8 = 27151, B = 15639058, arrivals 132/124. -/
theorem cell2_arrivals :
    iter 132 15639058 = 1 ∧ iter 124 140751521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15639058 ↔ P 140751521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 15639058 = iter 131 140751521 := by
  decide +kernel
/-- Cell 3 at j = 3393: u = 11 + 3393*16 = 54299, B = 31276306, arrivals 163/136. -/
theorem cell3_arrivals :
    iter 163 31276306 = 1 ∧ iter 136 281486753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31276306 ↔ P 281486753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31276306 ≠ iter k 281486753 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3393: u = 19 + 3393*32 = 108595, B = 62550802, arrivals 137/137. -/
theorem cell4_arrivals :
    iter 137 62550802 = 1 ∧ iter 137 562957217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62550802 ↔ P 562957217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 77, value 5033. -/
theorem cell4_meet : iter 77 62550802 = iter 77 562957217 := by
  decide +kernel
/-- Cell 5 at j = 3393: u = 3 + 3393*64 = 217155, B = 125081362, arrivals 146/192. -/
theorem cell5_arrivals :
    iter 146 125081362 = 1 ∧ iter 192 1125732257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125081362 ↔ P 1125732257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 191, value 2. -/
theorem cell5_meet : iter 191 125081362 = iter 191 1125732257 := by
  decide +kernel
/-- Cell 6 at j = 3393: u = 99 + 3393*128 = 434403, B = 250216210, arrivals 136/136. -/
theorem cell6_arrivals :
    iter 136 250216210 = 1 ∧ iter 136 2251945889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250216210 ↔ P 2251945889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 470216. -/
theorem cell6_meet : iter 36 250216210 = iter 36 2251945889 := by
  decide +kernel
/-- Cell 7 at j = 3393: u = 35 + 3393*256 = 868643, B = 500338450, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 500338450 = 1 ∧ iter 167 4503046049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500338450 ↔ P 4503046049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 75135512. -/
theorem cell7_meet : iter 17 500338450 = iter 17 4503046049 := by
  decide +kernel
/-- Cell 8 at j = 3393: u = 419 + 3393*512 = 1737635, B = 1000877842, arrivals 206/206. -/
theorem cell8_arrivals :
    iter 206 1000877842 = 1 ∧ iter 206 9007900577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1000877842 ↔ P 9007900577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 190224956. -/
theorem cell8_meet : iter 23 1000877842 = iter 23 9007900577 := by
  decide +kernel
/-- Cell 9 at j = 3393: u = 675 + 3393*1024 = 3475107, B = 2001661714, arrivals 177/158. -/
theorem cell9_arrivals :
    iter 177 2001661714 = 1 ∧ iter 158 18014955425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2001661714 ↔ P 18014955425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2001661714 ≠ iter k 18014955425 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3393: u = 163 + 3393*2048 = 6949027, B = 4002639634, arrivals 159/132. -/
theorem cell10_arrivals :
    iter 159 4002639634 = 1 ∧ iter 132 36023756705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4002639634 ↔ P 36023756705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4002639634 ≠ iter k 36023756705 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3393: u = 1187 + 3393*4096 = 13898915, B = 8005775122, arrivals 217/152. -/
theorem cell11_arrivals :
    iter 217 8005775122 = 1 ∧ iter 152 72051976097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8005775122 ↔ P 72051976097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8005775122 ≠ iter k 72051976097 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3393: u = 7331 + 3393*8192 = 27802787, B = 16014405394, arrivals 142/218. -/
theorem cell12_arrivals :
    iter 142 16014405394 = 1 ∧ iter 218 144129648545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16014405394 ↔ P 144129648545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 217, value 2. -/
theorem cell12_meet : iter 217 16014405394 = iter 217 144129648545 := by
  decide +kernel
/-- Cell 13 at j = 3393: u = 3235 + 3393*16384 = 55594147, B = 32022228754, arrivals 135/200. -/
theorem cell13_arrivals :
    iter 135 32022228754 = 1 ∧ iter 200 288200058785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32022228754 ↔ P 288200058785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32022228754 ≠ iter k 288200058785 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3393: u = 11427 + 3393*32768 = 111193251, B = 64047312658, arrivals 163/220. -/
theorem cell14_arrivals :
    iter 163 64047312658 = 1 ∧ iter 220 576425813921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64047312658 ↔ P 576425813921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 64047312658 ≠ iter k 576425813921 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3393: u = 27811 + 3393*131072 = 444755107, B = 256178941714, arrivals 157/165. -/
theorem cell16_arrivals :
    iter 157 256178941714 = 1 ∧ iter 165 2305610475425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256178941714 ↔ P 2305610475425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 164, value 2. -/
theorem cell16_meet : iter 164 256178941714 = iter 164 2305610475425 := by
  decide +kernel
/-- Cell 17 at j = 3393: u = 224419 + 3393*262144 = 889679011, B = 512455110418, arrivals 134/134. -/
theorem cell17_arrivals :
    iter 134 512455110418 = 1 ∧ iter 134 4612095993761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512455110418 ↔ P 4612095993761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 51, value 21424709. -/
theorem cell17_meet : iter 51 512455110418 = iter 51 4612095993761 := by
  decide +kernel
/-- Cell 18 at j = 3393: u = 93347 + 3393*524288 = 1779002531, B = 1024705457938, arrivals 167/167. -/
theorem cell18_arrivals :
    iter 167 1024705457938 = 1 ∧ iter 167 9222349121441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1024705457938 ↔ P 9222349121441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 105, value 18137. -/
theorem cell18_meet : iter 105 1024705457938 = iter 105 9222349121441 := by
  decide +kernel
/-- Cell 28 at j = 3393: u = 409824419 + 3393*452984832 = 1537387359395, B = 885535119011602, arrivals 229/210. -/
theorem cell28_arrivals :
    iter 229 885535119011602 = 1 ∧ iter 210 7969816071104417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 885535119011602 ↔ P 7969816071104417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 885535119011602 ≠ iter k 7969816071104417 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3393: [0, 1, 3, 9, 10, 11, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3908818 ≠ iter k 35179361 ∧
    iter k 7818130 ≠ iter k 70363169 ∧
    iter k 31276306 ≠ iter k 281486753 ∧
    iter k 2001661714 ≠ iter k 18014955425 ∧
    iter k 4002639634 ≠ iter k 36023756705 ∧
    iter k 8005775122 ≠ iter k 72051976097 ∧
    iter k 32022228754 ≠ iter k 288200058785 ∧
    iter k 64047312658 ≠ iter k 576425813921 ∧
    iter k 885535119011602 ≠ iter k 7969816071104417 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3393

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1168.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1168, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1168 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1168.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1168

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










/-- Cell 0 at j = 1168: u = 0 + 1168*2 = 2336, B = 1345618, arrivals 122/168. -/
theorem cell0_arrivals :
    iter 122 1345618 = 1 ∧ iter 168 12110561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1345618 ↔ P 12110561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 167, value 2. -/
theorem cell0_meet : iter 167 1345618 = iter 167 12110561 := by
  decide +kernel
/-- Cell 1 at j = 1168: u = 1 + 1168*4 = 4673, B = 2691730, arrivals 85/85. -/
theorem cell1_arrivals :
    iter 85 2691730 = 1 ∧ iter 85 24225569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2691730 ↔ P 24225569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 27, value 95924. -/
theorem cell1_meet : iter 27 2691730 = iter 27 24225569 := by
  decide +kernel
/-- Cell 2 at j = 1168: u = 7 + 1168*8 = 9351, B = 5386258, arrivals 151/94. -/
theorem cell2_arrivals :
    iter 151 5386258 = 1 ∧ iter 94 48476321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5386258 ↔ P 48476321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5386258 ≠ iter k 48476321 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1168: u = 11 + 1168*16 = 18699, B = 10770706, arrivals 179/68. -/
theorem cell3_arrivals :
    iter 179 10770706 = 1 ∧ iter 68 96936353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10770706 ↔ P 96936353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10770706 ≠ iter k 96936353 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1168: u = 19 + 1168*32 = 37395, B = 21539602, arrivals 69/99. -/
theorem cell4_arrivals :
    iter 69 21539602 = 1 ∧ iter 99 193856417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21539602 ↔ P 193856417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 98, value 2. -/
theorem cell4_meet : iter 98 21539602 = iter 98 193856417 := by
  decide +kernel
/-- Cell 5 at j = 1168: u = 3 + 1168*64 = 74755, B = 43058962, arrivals 173/154. -/
theorem cell5_arrivals :
    iter 173 43058962 = 1 ∧ iter 154 387530657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43058962 ↔ P 387530657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 43058962 ≠ iter k 387530657 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1168: u = 99 + 1168*128 = 149603, B = 86171410, arrivals 136/155. -/
theorem cell6_arrivals :
    iter 136 86171410 = 1 ∧ iter 155 775542689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86171410 ↔ P 775542689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 86171410 ≠ iter k 775542689 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1168: u = 35 + 1168*256 = 299043, B = 172248850, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 172248850 = 1 ∧ iter 137 1550239649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172248850 ↔ P 1550239649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 17244335. -/
theorem cell7_meet : iter 16 172248850 = iter 16 1550239649 := by
  decide +kernel
/-- Cell 8 at j = 1168: u = 419 + 1168*512 = 598435, B = 344698642, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 344698642 = 1 ∧ iter 138 3102287777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344698642 ↔ P 3102287777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 25881590. -/
theorem cell8_meet : iter 18 344698642 = iter 18 3102287777 := by
  decide +kernel
/-- Cell 9 at j = 1168: u = 675 + 1168*1024 = 1196707, B = 689303314, arrivals 139/139. -/
theorem cell9_arrivals :
    iter 139 689303314 = 1 ∧ iter 139 6203729825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 689303314 ↔ P 6203729825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 60, value 41033. -/
theorem cell9_meet : iter 60 689303314 = iter 60 6203729825 := by
  decide +kernel
/-- Cell 10 at j = 1168: u = 163 + 1168*2048 = 2392227, B = 1377922834, arrivals 102/178. -/
theorem cell10_arrivals :
    iter 102 1377922834 = 1 ∧ iter 178 12401305505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1377922834 ↔ P 12401305505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 177, value 2. -/
theorem cell10_meet : iter 177 1377922834 = iter 177 12401305505 := by
  decide +kernel
/-- Cell 11 at j = 1168: u = 1187 + 1168*4096 = 4785315, B = 2756341522, arrivals 141/217. -/
theorem cell11_arrivals :
    iter 141 2756341522 = 1 ∧ iter 217 24807073697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2756341522 ↔ P 24807073697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 216, value 2. -/
theorem cell11_meet : iter 216 2756341522 = iter 216 24807073697 := by
  decide +kernel
/-- Cell 12 at j = 1168: u = 7331 + 1168*8192 = 9575587, B = 5515538194, arrivals 180/156. -/
theorem cell12_arrivals :
    iter 180 5515538194 = 1 ∧ iter 156 49639843745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5515538194 ↔ P 49639843745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 179, value 2. -/
theorem cell12_meet : iter 179 5515538194 = iter 179 49639843745 := by
  decide +kernel
/-- Cell 13 at j = 1168: u = 3235 + 1168*16384 = 19139747, B = 11024494354, arrivals 173/181. -/
theorem cell13_arrivals :
    iter 173 11024494354 = 1 ∧ iter 181 99220449185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11024494354 ↔ P 99220449185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 180, value 2. -/
theorem cell13_meet : iter 180 11024494354 = iter 180 99220449185 := by
  decide +kernel
/-- Cell 14 at j = 1168: u = 11427 + 1168*32768 = 38284451, B = 22051843858, arrivals 182/182. -/
theorem cell14_arrivals :
    iter 182 22051843858 = 1 ∧ iter 182 198466594721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22051843858 ↔ P 198466594721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 33, value 36836120. -/
theorem cell14_meet : iter 33 22051843858 = iter 33 198466594721 := by
  decide +kernel
/-- Cell 16 at j = 1168: u = 27811 + 1168*131072 = 153119907, B = 88197066514, arrivals 111/111. -/
theorem cell16_arrivals :
    iter 111 88197066514 = 1 ∧ iter 111 793773598625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88197066514 ↔ P 793773598625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 68, value 61526. -/
theorem cell16_meet : iter 68 88197066514 = iter 68 793773598625 := by
  decide +kernel
/-- Cell 17 at j = 1168: u = 224419 + 1168*262144 = 306408611, B = 176491360018, arrivals 231/112. -/
theorem cell17_arrivals :
    iter 231 176491360018 = 1 ∧ iter 112 1588422240161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176491360018 ↔ P 1588422240161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 176491360018 ≠ iter k 1588422240161 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1168: u = 93347 + 1168*524288 = 612461731, B = 352777957138, arrivals 178/186. -/
theorem cell18_arrivals :
    iter 178 352777957138 = 1 ∧ iter 186 3175001614241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352777957138 ↔ P 3175001614241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 185, value 2. -/
theorem cell18_meet : iter 185 352777957138 = iter 185 3175001614241 := by
  decide +kernel
/-- Cell 28 at j = 1168: u = 409824419 + 1168*452984832 = 529496108195, B = 304989758320402, arrivals 210/218. -/
theorem cell28_arrivals :
    iter 210 304989758320402 = 1 ∧ iter 218 2744907824883617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304989758320402 ↔ P 2744907824883617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 217, value 2. -/
theorem cell28_meet : iter 217 304989758320402 = iter 217 2744907824883617 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1168: [2, 3, 5, 6, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5386258 ≠ iter k 48476321 ∧
    iter k 10770706 ≠ iter k 96936353 ∧
    iter k 43058962 ≠ iter k 387530657 ∧
    iter k 86171410 ≠ iter k 775542689 ∧
    iter k 176491360018 ≠ iter k 1588422240161 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1168

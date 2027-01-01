set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4177.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4177, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4177 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4177.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4177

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










/-- Cell 0 at j = 4177: u = 0 + 4177*2 = 8354, B = 4811986, arrivals 154/135. -/
theorem cell0_arrivals :
    iter 154 4811986 = 1 ∧ iter 135 43307873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4811986 ↔ P 43307873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4811986 ≠ iter k 43307873 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4177: u = 1 + 4177*4 = 16709, B = 9624466, arrivals 117/182. -/
theorem cell1_arrivals :
    iter 117 9624466 = 1 ∧ iter 182 86620193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9624466 ↔ P 86620193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9624466 ≠ iter k 86620193 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4177: u = 7 + 4177*8 = 33423, B = 19251730, arrivals 121/156. -/
theorem cell2_arrivals :
    iter 121 19251730 = 1 ∧ iter 156 173265569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19251730 ↔ P 173265569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19251730 ≠ iter k 173265569 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4177: u = 11 + 4177*16 = 66843, B = 38501650, arrivals 119/203. -/
theorem cell3_arrivals :
    iter 119 38501650 = 1 ∧ iter 203 346514849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38501650 ↔ P 346514849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 202, value 2. -/
theorem cell3_meet : iter 202 38501650 = iter 202 346514849 := by
  decide +kernel
/-- Cell 4 at j = 4177: u = 19 + 4177*32 = 133683, B = 77001490, arrivals 196/120. -/
theorem cell4_arrivals :
    iter 196 77001490 = 1 ∧ iter 120 693013409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77001490 ↔ P 693013409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 195, value 2. -/
theorem cell4_meet : iter 195 77001490 = iter 195 693013409 := by
  decide +kernel
/-- Cell 5 at j = 4177: u = 3 + 4177*64 = 267331, B = 153982738, arrivals 121/159. -/
theorem cell5_arrivals :
    iter 121 153982738 = 1 ∧ iter 159 1385844641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153982738 ↔ P 1385844641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 158, value 2. -/
theorem cell5_meet : iter 158 153982738 = iter 158 1385844641 := by
  decide +kernel
/-- Cell 6 at j = 4177: u = 99 + 4177*128 = 534755, B = 308018962, arrivals 198/198. -/
theorem cell6_arrivals :
    iter 198 308018962 = 1 ∧ iter 198 2772170657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308018962 ↔ P 2772170657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 123, value 299. -/
theorem cell6_meet : iter 123 308018962 = iter 123 2772170657 := by
  decide +kernel
/-- Cell 7 at j = 4177: u = 35 + 4177*256 = 1069347, B = 615943954, arrivals 123/123. -/
theorem cell7_arrivals :
    iter 123 615943954 = 1 ∧ iter 123 5543495585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615943954 ↔ P 5543495585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 92495918. -/
theorem cell7_meet : iter 17 615943954 = iter 17 5543495585 := by
  decide +kernel
/-- Cell 8 at j = 4177: u = 419 + 4177*512 = 2139043, B = 1232088850, arrivals 200/162. -/
theorem cell8_arrivals :
    iter 200 1232088850 = 1 ∧ iter 162 11088799649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1232088850 ↔ P 11088799649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 199, value 2. -/
theorem cell8_meet : iter 199 1232088850 = iter 199 11088799649 := by
  decide +kernel
/-- Cell 9 at j = 4177: u = 675 + 4177*1024 = 4277923, B = 2464083730, arrivals 125/60. -/
theorem cell9_arrivals :
    iter 125 2464083730 = 1 ∧ iter 60 22176753569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2464083730 ↔ P 22176753569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2464083730 ≠ iter k 22176753569 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4177: u = 163 + 4177*2048 = 8554659, B = 4927483666, arrivals 145/145. -/
theorem cell10_arrivals :
    iter 145 4927483666 = 1 ∧ iter 145 44347352993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4927483666 ↔ P 44347352993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 35, value 6173273. -/
theorem cell10_meet : iter 35 4927483666 = iter 35 44347352993 := by
  decide +kernel
/-- Cell 11 at j = 4177: u = 1187 + 4177*4096 = 17110179, B = 9855463186, arrivals 222/127. -/
theorem cell11_arrivals :
    iter 222 9855463186 = 1 ∧ iter 127 88699168673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9855463186 ↔ P 88699168673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9855463186 ≠ iter k 88699168673 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4177: u = 7331 + 4177*8192 = 34225315, B = 19713781522, arrivals 131/128. -/
theorem cell12_arrivals :
    iter 131 19713781522 = 1 ∧ iter 128 177424033697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19713781522 ↔ P 177424033697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19713781522 ≠ iter k 177424033697 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4177: u = 3235 + 4177*16384 = 68439203, B = 39420981010, arrivals 102/129. -/
theorem cell13_arrivals :
    iter 102 39420981010 = 1 ∧ iter 129 354788829089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39420981010 ↔ P 354788829089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39420981010 ≠ iter k 354788829089 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4177: u = 11427 + 4177*32768 = 136883363, B = 78844817170, arrivals 187/149. -/
theorem cell14_arrivals :
    iter 187 78844817170 = 1 ∧ iter 149 709603354529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78844817170 ↔ P 709603354529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 186, value 2. -/
theorem cell14_meet : iter 186 78844817170 = iter 186 709603354529 := by
  decide +kernel
/-- Cell 16 at j = 4177: u = 27811 + 4177*131072 = 547515555, B = 315368959762, arrivals 197/178. -/
theorem cell16_arrivals :
    iter 197 315368959762 = 1 ∧ iter 178 2838320637857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315368959762 ↔ P 2838320637857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 315368959762 ≠ iter k 2838320637857 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4177: u = 224419 + 4177*262144 = 1095199907, B = 630835146514, arrivals 209/179. -/
theorem cell17_arrivals :
    iter 209 630835146514 = 1 ∧ iter 179 5677516318625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 630835146514 ↔ P 5677516318625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 208, value 2. -/
theorem cell17_meet : iter 208 630835146514 = iter 208 5677516318625 := by
  decide +kernel
/-- Cell 18 at j = 4177: u = 93347 + 4177*524288 = 2190044323, B = 1261465530130, arrivals 191/199. -/
theorem cell18_arrivals :
    iter 191 1261465530130 = 1 ∧ iter 199 11353189771169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1261465530130 ↔ P 11353189771169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 198, value 2. -/
theorem cell18_meet : iter 198 1261465530130 = iter 198 11353189771169 := by
  decide +kernel
/-- Cell 28 at j = 4177: u = 409824419 + 4177*452984832 = 1892527467683, B = 1090095821385490, arrivals 234/272. -/
theorem cell28_arrivals :
    iter 234 1090095821385490 = 1 ∧ iter 272 9810862392469409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1090095821385490 ↔ P 9810862392469409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 271, value 2. -/
theorem cell28_meet : iter 271 1090095821385490 = iter 271 9810862392469409 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 4177: [0, 1, 2, 9, 11, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4811986 ≠ iter k 43307873 ∧
    iter k 9624466 ≠ iter k 86620193 ∧
    iter k 19251730 ≠ iter k 173265569 ∧
    iter k 2464083730 ≠ iter k 22176753569 ∧
    iter k 9855463186 ≠ iter k 88699168673 ∧
    iter k 19713781522 ≠ iter k 177424033697 ∧
    iter k 39420981010 ≠ iter k 354788829089 ∧
    iter k 315368959762 ≠ iter k 2838320637857 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ4177

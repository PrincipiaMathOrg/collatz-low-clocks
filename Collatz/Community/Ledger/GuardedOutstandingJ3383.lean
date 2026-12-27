set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3383.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3383, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3383 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3383.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3383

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










/-- Cell 0 at j = 3383: u = 0 + 3383*2 = 6766, B = 3897298, arrivals 168/49. -/
theorem cell0_arrivals :
    iter 168 3897298 = 1 ∧ iter 49 35075681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3897298 ↔ P 35075681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3897298 ≠ iter k 35075681 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3383: u = 1 + 3383*4 = 13533, B = 7795090, arrivals 69/118. -/
theorem cell1_arrivals :
    iter 69 7795090 = 1 ∧ iter 118 70155809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7795090 ↔ P 70155809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7795090 ≠ iter k 70155809 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3383: u = 7 + 3383*8 = 27071, B = 15592978, arrivals 151/67. -/
theorem cell2_arrivals :
    iter 151 15592978 = 1 ∧ iter 67 140336801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15592978 ↔ P 140336801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 150, value 2. -/
theorem cell2_meet : iter 150 15592978 = iter 150 140336801 := by
  decide +kernel
/-- Cell 3 at j = 3383: u = 11 + 3383*16 = 54139, B = 31184146, arrivals 87/217. -/
theorem cell3_arrivals :
    iter 87 31184146 = 1 ∧ iter 217 280657313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31184146 ↔ P 280657313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 216, value 2. -/
theorem cell3_meet : iter 216 31184146 = iter 216 280657313 := by
  decide +kernel
/-- Cell 4 at j = 3383: u = 19 + 3383*32 = 108275, B = 62366482, arrivals 107/121. -/
theorem cell4_arrivals :
    iter 107 62366482 = 1 ∧ iter 121 561298337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62366482 ↔ P 561298337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 120, value 2. -/
theorem cell4_meet : iter 120 62366482 = iter 120 561298337 := by
  decide +kernel
/-- Cell 5 at j = 3383: u = 3 + 3383*64 = 216515, B = 124712722, arrivals 173/108. -/
theorem cell5_arrivals :
    iter 173 124712722 = 1 ∧ iter 108 1122414497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124712722 ↔ P 1122414497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 124712722 ≠ iter k 1122414497 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3383: u = 99 + 3383*128 = 433123, B = 249478930, arrivals 155/155. -/
theorem cell6_arrivals :
    iter 155 249478930 = 1 ∧ iter 155 2245310369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249478930 ↔ P 2245310369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 39, value 128166401. -/
theorem cell6_meet : iter 39 249478930 = iter 39 2245310369 := by
  decide +kernel
/-- Cell 7 at j = 3383: u = 35 + 3383*256 = 866083, B = 498863890, arrivals 213/213. -/
theorem cell7_arrivals :
    iter 213 498863890 = 1 ∧ iter 213 4489775009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498863890 ↔ P 4489775009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 147, value 47. -/
theorem cell7_meet : iter 147 498863890 = iter 147 4489775009 := by
  decide +kernel
/-- Cell 8 at j = 3383: u = 419 + 3383*512 = 1732515, B = 997928722, arrivals 111/168. -/
theorem cell8_arrivals :
    iter 111 997928722 = 1 ∧ iter 168 8981358497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 997928722 ↔ P 8981358497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 997928722 ≠ iter k 8981358497 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3383: u = 675 + 3383*1024 = 3464867, B = 1995763474, arrivals 112/112. -/
theorem cell9_arrivals :
    iter 112 1995763474 = 1 ∧ iter 112 17961871265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1995763474 ↔ P 17961871265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 21072836. -/
theorem cell9_meet : iter 24 1995763474 = iter 24 17961871265 := by
  decide +kernel
/-- Cell 10 at j = 3383: u = 163 + 3383*2048 = 6928547, B = 3990843154, arrivals 143/178. -/
theorem cell10_arrivals :
    iter 143 3990843154 = 1 ∧ iter 178 35917588385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3990843154 ↔ P 35917588385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3990843154 ≠ iter k 35917588385 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3383: u = 1187 + 3383*4096 = 13857955, B = 7982182162, arrivals 179/144. -/
theorem cell11_arrivals :
    iter 179 7982182162 = 1 ∧ iter 144 71839639457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7982182162 ↔ P 71839639457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7982182162 ≠ iter k 71839639457 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3383: u = 7331 + 3383*8192 = 27720867, B = 15967219474, arrivals 180/180. -/
theorem cell12_arrivals :
    iter 180 15967219474 = 1 ∧ iter 180 143704975265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15967219474 ↔ P 143704975265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 158, value 524. -/
theorem cell12_meet : iter 158 15967219474 = iter 158 143704975265 := by
  decide +kernel
/-- Cell 13 at j = 3383: u = 3235 + 3383*16384 = 55430307, B = 31927856914, arrivals 146/238. -/
theorem cell13_arrivals :
    iter 146 31927856914 = 1 ∧ iter 238 287350712225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31927856914 ↔ P 287350712225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 237, value 2. -/
theorem cell13_meet : iter 237 31927856914 = iter 237 287350712225 := by
  decide +kernel
/-- Cell 14 at j = 3383: u = 11427 + 3383*32768 = 110865571, B = 63858568978, arrivals 220/147. -/
theorem cell14_arrivals :
    iter 220 63858568978 = 1 ∧ iter 147 574727120801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63858568978 ↔ P 574727120801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 63858568978 ≠ iter k 574727120801 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3383: u = 27811 + 3383*131072 = 443444387, B = 255423966994, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 255423966994 = 1 ∧ iter 149 2298815702945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255423966994 ↔ P 2298815702945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 284445686. -/
theorem cell16_meet : iter 32 255423966994 = iter 32 2298815702945 := by
  decide +kernel
/-- Cell 17 at j = 3383: u = 224419 + 3383*262144 = 887057571, B = 510945160978, arrivals 166/223. -/
theorem cell17_arrivals :
    iter 166 510945160978 = 1 ∧ iter 223 4598506448801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510945160978 ↔ P 4598506448801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 510945160978 ≠ iter k 4598506448801 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3383: u = 93347 + 3383*524288 = 1773759651, B = 1021685559058, arrivals 135/186. -/
theorem cell18_arrivals :
    iter 135 1021685559058 = 1 ∧ iter 186 9195170031521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1021685559058 ↔ P 9195170031521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1021685559058 ≠ iter k 9195170031521 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3383: u = 409824419 + 3383*452984832 = 1532857511075, B = 882925926379282, arrivals 256/256. -/
theorem cell28_arrivals :
    iter 256 882925926379282 = 1 ∧ iter 256 7946333337413537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 882925926379282 ↔ P 7946333337413537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 183, value 50915. -/
theorem cell28_meet : iter 183 882925926379282 = iter 183 7946333337413537 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3383: [0, 1, 5, 8, 10, 11, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3897298 ≠ iter k 35075681 ∧
    iter k 7795090 ≠ iter k 70155809 ∧
    iter k 124712722 ≠ iter k 1122414497 ∧
    iter k 997928722 ≠ iter k 8981358497 ∧
    iter k 3990843154 ≠ iter k 35917588385 ∧
    iter k 7982182162 ≠ iter k 71839639457 ∧
    iter k 63858568978 ≠ iter k 574727120801 ∧
    iter k 510945160978 ≠ iter k 4598506448801 ∧
    iter k 1021685559058 ≠ iter k 9195170031521 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3383

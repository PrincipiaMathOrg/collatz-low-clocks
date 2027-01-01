set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3854.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3854, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3854 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3854.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3854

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










/-- Cell 0 at j = 3854: u = 0 + 3854*2 = 7708, B = 4439890, arrivals 111/184. -/
theorem cell0_arrivals :
    iter 111 4439890 = 1 ∧ iter 184 39959009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4439890 ↔ P 39959009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4439890 ≠ iter k 39959009 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3854: u = 1 + 3854*4 = 15417, B = 8880274, arrivals 112/112. -/
theorem cell1_arrivals :
    iter 112 8880274 = 1 ∧ iter 112 79922465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8880274 ↔ P 79922465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 83, value 911. -/
theorem cell1_meet : iter 83 8880274 = iter 83 79922465 := by
  decide +kernel
/-- Cell 2 at j = 3854: u = 7 + 3854*8 = 30839, B = 17763346, arrivals 83/281. -/
theorem cell2_arrivals :
    iter 83 17763346 = 1 ∧ iter 281 159870113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17763346 ↔ P 159870113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 280, value 2. -/
theorem cell2_meet : iter 280 17763346 = iter 280 159870113 := by
  decide +kernel
/-- Cell 3 at j = 3854: u = 11 + 3854*16 = 61675, B = 35524882, arrivals 149/133. -/
theorem cell3_arrivals :
    iter 149 35524882 = 1 ∧ iter 133 319723937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35524882 ↔ P 319723937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 35524882 = iter 148 319723937 := by
  decide +kernel
/-- Cell 4 at j = 3854: u = 19 + 3854*32 = 123347, B = 71047954, arrivals 115/115. -/
theorem cell4_arrivals :
    iter 115 71047954 = 1 ∧ iter 115 639431585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71047954 ↔ P 639431585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 39, value 50069. -/
theorem cell4_meet : iter 39 71047954 = iter 39 639431585 := by
  decide +kernel
/-- Cell 5 at j = 3854: u = 3 + 3854*64 = 246659, B = 142075666, arrivals 116/116. -/
theorem cell5_arrivals :
    iter 116 142075666 = 1 ∧ iter 116 1278680993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142075666 ↔ P 1278680993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 54, value 180425. -/
theorem cell5_meet : iter 54 142075666 = iter 54 1278680993 := by
  decide +kernel
/-- Cell 6 at j = 3854: u = 99 + 3854*128 = 493411, B = 284204818, arrivals 101/185. -/
theorem cell6_arrivals :
    iter 101 284204818 = 1 ∧ iter 185 2557843361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284204818 ↔ P 2557843361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 184, value 2. -/
theorem cell6_meet : iter 184 284204818 = iter 184 2557843361 := by
  decide +kernel
/-- Cell 7 at j = 3854: u = 35 + 3854*256 = 986659, B = 568315666, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 568315666 = 1 ∧ iter 126 5114840993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568315666 ↔ P 5114840993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 26, value 40504880. -/
theorem cell7_meet : iter 26 568315666 = iter 26 5114840993 := by
  decide +kernel
/-- Cell 8 at j = 3854: u = 419 + 3854*512 = 1973667, B = 1136832274, arrivals 187/187. -/
theorem cell8_arrivals :
    iter 187 1136832274 = 1 ∧ iter 187 10231490465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1136832274 ↔ P 10231490465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 128038043. -/
theorem cell8_meet : iter 19 1136832274 = iter 19 10231490465 := by
  decide +kernel
/-- Cell 9 at j = 3854: u = 675 + 3854*1024 = 3947171, B = 2273570578, arrivals 104/166. -/
theorem cell9_arrivals :
    iter 104 2273570578 = 1 ∧ iter 166 20462135201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2273570578 ↔ P 20462135201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 165, value 2. -/
theorem cell9_meet : iter 165 2273570578 = iter 165 20462135201 := by
  decide +kernel
/-- Cell 10 at j = 3854: u = 163 + 3854*2048 = 7893155, B = 4546457362, arrivals 64/205. -/
theorem cell10_arrivals :
    iter 64 4546457362 = 1 ∧ iter 205 40918116257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4546457362 ↔ P 40918116257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4546457362 ≠ iter k 40918116257 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3854: u = 1187 + 3854*4096 = 15787171, B = 9093410578, arrivals 176/176. -/
theorem cell11_arrivals :
    iter 176 9093410578 = 1 ∧ iter 176 81840695201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9093410578 ↔ P 81840695201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 70, value 3468278. -/
theorem cell11_meet : iter 70 9093410578 = iter 70 81840695201 := by
  decide +kernel
/-- Cell 12 at j = 3854: u = 7331 + 3854*8192 = 31579299, B = 18189676306, arrivals 93/123. -/
theorem cell12_arrivals :
    iter 93 18189676306 = 1 ∧ iter 123 163707086753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18189676306 ↔ P 163707086753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 122, value 2. -/
theorem cell12_meet : iter 122 18189676306 = iter 122 163707086753 := by
  decide +kernel
/-- Cell 13 at j = 3854: u = 3235 + 3854*16384 = 63147171, B = 36372770578, arrivals 197/197. -/
theorem cell13_arrivals :
    iter 197 36372770578 = 1 ∧ iter 197 327354935201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36372770578 ↔ P 327354935201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 62, value 4871645. -/
theorem cell13_meet : iter 62 36372770578 = iter 62 327354935201 := by
  decide +kernel
/-- Cell 14 at j = 3854: u = 11427 + 3854*32768 = 126299299, B = 72748396306, arrivals 114/198. -/
theorem cell14_arrivals :
    iter 114 72748396306 = 1 ∧ iter 198 654735566753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72748396306 ↔ P 654735566753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 197, value 2. -/
theorem cell14_meet : iter 197 72748396306 = iter 197 654735566753 := by
  decide +kernel
/-- Cell 16 at j = 3854: u = 27811 + 3854*131072 = 505179299, B = 290983276306, arrivals 284/146. -/
theorem cell16_arrivals :
    iter 284 290983276306 = 1 ∧ iter 146 2618849486753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290983276306 ↔ P 2618849486753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 283, value 2. -/
theorem cell16_meet : iter 283 290983276306 = iter 283 2618849486753 := by
  decide +kernel
/-- Cell 17 at j = 3854: u = 224419 + 3854*262144 = 1010527395, B = 582063779602, arrivals 296/147. -/
theorem cell17_arrivals :
    iter 296 582063779602 = 1 ∧ iter 147 5238574016417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582063779602 ↔ P 5238574016417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 582063779602 ≠ iter k 5238574016417 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3854: u = 93347 + 3854*524288 = 2020699299, B = 1163922796306, arrivals 156/164. -/
theorem cell18_arrivals :
    iter 156 1163922796306 = 1 ∧ iter 164 10475305166753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1163922796306 ↔ P 10475305166753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 163, value 2. -/
theorem cell18_meet : iter 163 1163922796306 = iter 163 10475305166753 := by
  decide +kernel
/-- Cell 28 at j = 3854: u = 409824419 + 3854*452984832 = 1746213366947, B = 1005818899361554, arrivals 234/234. -/
theorem cell28_arrivals :
    iter 234 1005818899361554 = 1 ∧ iter 234 9052370094253985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1005818899361554 ↔ P 9052370094253985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 299031084569. -/
theorem cell28_meet : iter 45 1005818899361554 = iter 45 9052370094253985 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3854: [0, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4439890 ≠ iter k 39959009 ∧
    iter k 4546457362 ≠ iter k 40918116257 ∧
    iter k 582063779602 ≠ iter k 5238574016417 :=
  ⟨cell0_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3854

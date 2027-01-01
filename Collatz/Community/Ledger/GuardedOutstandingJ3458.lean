set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3458.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3458, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3458 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3458.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3458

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










/-- Cell 0 at j = 3458: u = 0 + 3458*2 = 6916, B = 3983698, arrivals 84/84. -/
theorem cell0_arrivals :
    iter 84 3983698 = 1 ∧ iter 84 35853281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3983698 ↔ P 35853281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 38, value 1364384. -/
theorem cell0_meet : iter 38 3983698 = iter 38 35853281 := by
  decide +kernel
/-- Cell 1 at j = 3458: u = 1 + 3458*4 = 13833, B = 7967890, arrivals 85/112. -/
theorem cell1_arrivals :
    iter 85 7967890 = 1 ∧ iter 112 71711009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7967890 ↔ P 71711009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7967890 ≠ iter k 71711009 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3458: u = 7 + 3458*8 = 27671, B = 15938578, arrivals 124/143. -/
theorem cell2_arrivals :
    iter 124 15938578 = 1 ∧ iter 143 143447201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15938578 ↔ P 143447201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15938578 ≠ iter k 143447201 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3458: u = 11 + 3458*16 = 55339, B = 31875346, arrivals 52/152. -/
theorem cell3_arrivals :
    iter 52 31875346 = 1 ∧ iter 152 286878113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31875346 ↔ P 286878113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 151, value 2. -/
theorem cell3_meet : iter 151 31875346 = iter 151 286878113 := by
  decide +kernel
/-- Cell 4 at j = 3458: u = 19 + 3458*32 = 110675, B = 63748882, arrivals 145/107. -/
theorem cell4_arrivals :
    iter 145 63748882 = 1 ∧ iter 107 573739937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63748882 ↔ P 573739937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 63748882 = iter 144 573739937 := by
  decide +kernel
/-- Cell 5 at j = 3458: u = 3 + 3458*64 = 221315, B = 127477522, arrivals 116/238. -/
theorem cell5_arrivals :
    iter 116 127477522 = 1 ∧ iter 238 1147297697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127477522 ↔ P 1147297697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 237, value 2. -/
theorem cell5_meet : iter 237 127477522 = iter 237 1147297697 := by
  decide +kernel
/-- Cell 6 at j = 3458: u = 99 + 3458*128 = 442723, B = 255008530, arrivals 201/147. -/
theorem cell6_arrivals :
    iter 201 255008530 = 1 ∧ iter 147 2295076769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255008530 ↔ P 2295076769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 200, value 2. -/
theorem cell6_meet : iter 200 255008530 = iter 200 2295076769 := by
  decide +kernel
/-- Cell 7 at j = 3458: u = 35 + 3458*256 = 885283, B = 509923090, arrivals 194/194. -/
theorem cell7_arrivals :
    iter 194 509923090 = 1 ∧ iter 194 4589307809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509923090 ↔ P 4589307809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 113, value 695. -/
theorem cell7_meet : iter 113 509923090 = iter 113 4589307809 := by
  decide +kernel
/-- Cell 8 at j = 3458: u = 419 + 3458*512 = 1770915, B = 1020047122, arrivals 122/149. -/
theorem cell8_arrivals :
    iter 122 1020047122 = 1 ∧ iter 149 9180424097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1020047122 ↔ P 9180424097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1020047122 ≠ iter k 9180424097 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3458: u = 675 + 3458*1024 = 3541667, B = 2040000274, arrivals 93/177. -/
theorem cell9_arrivals :
    iter 93 2040000274 = 1 ∧ iter 177 18360002465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2040000274 ↔ P 18360002465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 176, value 2. -/
theorem cell9_meet : iter 176 2040000274 = iter 176 18360002465 := by
  decide +kernel
/-- Cell 10 at j = 3458: u = 163 + 3458*2048 = 7082147, B = 4079316754, arrivals 151/124. -/
theorem cell10_arrivals :
    iter 151 4079316754 = 1 ∧ iter 124 36713850785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4079316754 ↔ P 36713850785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4079316754 ≠ iter k 36713850785 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3458: u = 1187 + 3458*4096 = 14165155, B = 8159129362, arrivals 152/236. -/
theorem cell11_arrivals :
    iter 152 8159129362 = 1 ∧ iter 236 73432164257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8159129362 ↔ P 73432164257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 235, value 2. -/
theorem cell11_meet : iter 235 8159129362 = iter 235 73432164257 := by
  decide +kernel
/-- Cell 12 at j = 3458: u = 7331 + 3458*8192 = 28335267, B = 16321113874, arrivals 161/245. -/
theorem cell12_arrivals :
    iter 161 16321113874 = 1 ∧ iter 245 146890024865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16321113874 ↔ P 146890024865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 244, value 2. -/
theorem cell12_meet : iter 244 16321113874 = iter 244 146890024865 := by
  decide +kernel
/-- Cell 13 at j = 3458: u = 3235 + 3458*16384 = 56659107, B = 32635645714, arrivals 127/181. -/
theorem cell13_arrivals :
    iter 127 32635645714 = 1 ∧ iter 181 293720811425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32635645714 ↔ P 293720811425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 180, value 2. -/
theorem cell13_meet : iter 180 32635645714 = iter 180 293720811425 := by
  decide +kernel
/-- Cell 14 at j = 3458: u = 11427 + 3458*32768 = 113323171, B = 65274146578, arrivals 98/201. -/
theorem cell14_arrivals :
    iter 98 65274146578 = 1 ∧ iter 201 587467319201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65274146578 ↔ P 587467319201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 65274146578 ≠ iter k 587467319201 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3458: u = 27811 + 3458*131072 = 453274787, B = 261086277394, arrivals 249/249. -/
theorem cell16_arrivals :
    iter 249 261086277394 = 1 ∧ iter 249 2349776496545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261086277394 ↔ P 2349776496545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 387668477. -/
theorem cell16_meet : iter 30 261086277394 = iter 30 2349776496545 := by
  decide +kernel
/-- Cell 17 at j = 3458: u = 224419 + 3458*262144 = 906718371, B = 522269781778, arrivals 185/212. -/
theorem cell17_arrivals :
    iter 185 522269781778 = 1 ∧ iter 212 4700428036001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522269781778 ↔ P 4700428036001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 522269781778 ≠ iter k 4700428036001 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3458: u = 93347 + 3458*524288 = 1813081251, B = 1044334800658, arrivals 251/251. -/
theorem cell18_arrivals :
    iter 251 1044334800658 = 1 ∧ iter 251 9399013205921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1044334800658 ↔ P 9399013205921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 52, value 5304874430. -/
theorem cell18_meet : iter 52 1044334800658 = iter 52 9399013205921 := by
  decide +kernel
/-- Cell 28 at j = 3458: u = 409824419 + 3458*452984832 = 1566831373475, B = 902494871121682, arrivals 248/218. -/
theorem cell28_arrivals :
    iter 248 902494871121682 = 1 ∧ iter 218 8122453840095137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 902494871121682 ↔ P 8122453840095137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 247, value 2. -/
theorem cell28_meet : iter 247 902494871121682 = iter 247 8122453840095137 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3458: [1, 2, 8, 10, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7967890 ≠ iter k 71711009 ∧
    iter k 15938578 ≠ iter k 143447201 ∧
    iter k 1020047122 ≠ iter k 9180424097 ∧
    iter k 4079316754 ≠ iter k 36713850785 ∧
    iter k 65274146578 ≠ iter k 587467319201 ∧
    iter k 522269781778 ≠ iter k 4700428036001 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell8_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3458

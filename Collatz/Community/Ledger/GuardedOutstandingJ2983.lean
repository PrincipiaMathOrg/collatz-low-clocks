set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2983.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2983, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2983 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2983.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2983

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










/-- Cell 0 at j = 2983: u = 0 + 2983*2 = 5966, B = 3436498, arrivals 87/144. -/
theorem cell0_arrivals :
    iter 87 3436498 = 1 ∧ iter 144 30928481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3436498 ↔ P 30928481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3436498 ≠ iter k 30928481 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2983: u = 1 + 2983*4 = 11933, B = 6873490, arrivals 88/126. -/
theorem cell1_arrivals :
    iter 88 6873490 = 1 ∧ iter 126 61861409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6873490 ↔ P 61861409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 125, value 2. -/
theorem cell1_meet : iter 125 6873490 = iter 125 61861409 := by
  decide +kernel
/-- Cell 2 at j = 2983: u = 7 + 2983*8 = 23871, B = 13749778, arrivals 89/89. -/
theorem cell2_arrivals :
    iter 89 13749778 = 1 ∧ iter 89 123748001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13749778 ↔ P 123748001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 49, value 767. -/
theorem cell2_meet : iter 49 13749778 = iter 49 123748001 := by
  decide +kernel
/-- Cell 3 at j = 2983: u = 11 + 2983*16 = 47739, B = 27497746, arrivals 74/109. -/
theorem cell3_arrivals :
    iter 74 27497746 = 1 ∧ iter 109 247479713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27497746 ↔ P 247479713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27497746 ≠ iter k 247479713 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2983: u = 19 + 2983*32 = 95475, B = 54993682, arrivals 75/121. -/
theorem cell4_arrivals :
    iter 75 54993682 = 1 ∧ iter 121 494943137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54993682 ↔ P 494943137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 120, value 2. -/
theorem cell4_meet : iter 120 54993682 = iter 120 494943137 := by
  decide +kernel
/-- Cell 5 at j = 2983: u = 3 + 2983*64 = 190915, B = 109967122, arrivals 149/149. -/
theorem cell5_arrivals :
    iter 149 109967122 = 1 ∧ iter 149 989704097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109967122 ↔ P 989704097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 83, value 47. -/
theorem cell5_meet : iter 83 109967122 = iter 83 989704097 := by
  decide +kernel
/-- Cell 6 at j = 2983: u = 99 + 2983*128 = 381923, B = 219987730, arrivals 196/112. -/
theorem cell6_arrivals :
    iter 196 219987730 = 1 ∧ iter 112 1979889569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219987730 ↔ P 1979889569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 195, value 2. -/
theorem cell6_meet : iter 195 219987730 = iter 195 1979889569 := by
  decide +kernel
/-- Cell 7 at j = 2983: u = 35 + 2983*256 = 763683, B = 439881490, arrivals 132/151. -/
theorem cell7_arrivals :
    iter 132 439881490 = 1 ∧ iter 151 3958933409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439881490 ↔ P 3958933409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 439881490 ≠ iter k 3958933409 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2983: u = 419 + 2983*512 = 1527715, B = 879963922, arrivals 95/209. -/
theorem cell8_arrivals :
    iter 95 879963922 = 1 ∧ iter 209 7919675297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 879963922 ↔ P 7919675297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 208, value 2. -/
theorem cell8_meet : iter 208 879963922 = iter 208 7919675297 := by
  decide +kernel
/-- Cell 9 at j = 2983: u = 675 + 2983*1024 = 3055267, B = 1759833874, arrivals 153/137. -/
theorem cell9_arrivals :
    iter 153 1759833874 = 1 ∧ iter 137 15838504865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1759833874 ↔ P 15838504865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 152, value 2. -/
theorem cell9_meet : iter 152 1759833874 = iter 152 15838504865 := by
  decide +kernel
/-- Cell 10 at j = 2983: u = 163 + 2983*2048 = 6109347, B = 3518983954, arrivals 116/154. -/
theorem cell10_arrivals :
    iter 116 3518983954 = 1 ∧ iter 154 31670855585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3518983954 ↔ P 31670855585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 153, value 2. -/
theorem cell10_meet : iter 153 3518983954 = iter 153 31670855585 := by
  decide +kernel
/-- Cell 11 at j = 2983: u = 1187 + 2983*4096 = 12219555, B = 7038463762, arrivals 155/155. -/
theorem cell11_arrivals :
    iter 155 7038463762 = 1 ∧ iter 155 63346173857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7038463762 ↔ P 63346173857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 41803661. -/
theorem cell11_meet : iter 28 7038463762 = iter 28 63346173857 := by
  decide +kernel
/-- Cell 12 at j = 2983: u = 7331 + 2983*8192 = 24444067, B = 14079782674, arrivals 175/175. -/
theorem cell12_arrivals :
    iter 175 14079782674 = 1 ∧ iter 175 126718044065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14079782674 ↔ P 126718044065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 41, value 22324988. -/
theorem cell12_meet : iter 41 14079782674 = iter 41 126718044065 := by
  decide +kernel
/-- Cell 13 at j = 2983: u = 3235 + 2983*16384 = 48876707, B = 28152983314, arrivals 157/141. -/
theorem cell13_arrivals :
    iter 157 28152983314 = 1 ∧ iter 141 253376849825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28152983314 ↔ P 253376849825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 156, value 2. -/
theorem cell13_meet : iter 156 28152983314 = iter 156 253376849825 := by
  decide +kernel
/-- Cell 14 at j = 2983: u = 11427 + 2983*32768 = 97758371, B = 56308821778, arrivals 139/288. -/
theorem cell14_arrivals :
    iter 139 56308821778 = 1 ∧ iter 288 506779396001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56308821778 ↔ P 506779396001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 56308821778 ≠ iter k 506779396001 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2983: u = 27811 + 2983*131072 = 391015587, B = 225224978194, arrivals 179/179. -/
theorem cell16_arrivals :
    iter 179 225224978194 = 1 ∧ iter 179 2027024803745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225224978194 ↔ P 2027024803745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 334420580. -/
theorem cell16_meet : iter 30 225224978194 = iter 30 2027024803745 := by
  decide +kernel
/-- Cell 17 at j = 2983: u = 224419 + 2983*262144 = 782199971, B = 450547183378, arrivals 153/218. -/
theorem cell17_arrivals :
    iter 153 450547183378 = 1 ∧ iter 218 4054924650401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450547183378 ↔ P 4054924650401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 450547183378 ≠ iter k 4054924650401 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2983: u = 93347 + 2983*524288 = 1564044451, B = 900889603858, arrivals 181/146. -/
theorem cell18_arrivals :
    iter 181 900889603858 = 1 ∧ iter 146 8108006434721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 900889603858 ↔ P 8108006434721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 900889603858 ≠ iter k 8108006434721 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2983: u = 409824419 + 2983*452984832 = 1351663578275, B = 778558221086482, arrivals 213/213. -/
theorem cell28_arrivals :
    iter 213 778558221086482 = 1 ∧ iter 213 7007023989778337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 778558221086482 ↔ P 7007023989778337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 150, value 110603. -/
theorem cell28_meet : iter 150 778558221086482 = iter 150 7007023989778337 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2983: [0, 3, 7, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3436498 ≠ iter k 30928481 ∧
    iter k 27497746 ≠ iter k 247479713 ∧
    iter k 439881490 ≠ iter k 3958933409 ∧
    iter k 56308821778 ≠ iter k 506779396001 ∧
    iter k 450547183378 ≠ iter k 4054924650401 ∧
    iter k 900889603858 ≠ iter k 8108006434721 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell7_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2983

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4008.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4008, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4008 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4008.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4008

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










/-- Cell 0 at j = 4008: u = 0 + 4008*2 = 8016, B = 4617298, arrivals 138/89. -/
theorem cell0_arrivals :
    iter 138 4617298 = 1 ∧ iter 89 41555681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4617298 ↔ P 41555681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4617298 ≠ iter k 41555681 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4008: u = 1 + 4008*4 = 16033, B = 9235090, arrivals 82/139. -/
theorem cell1_arrivals :
    iter 82 9235090 = 1 ∧ iter 139 83115809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9235090 ↔ P 83115809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9235090 ≠ iter k 83115809 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4008: u = 7 + 4008*8 = 32071, B = 18472978, arrivals 124/140. -/
theorem cell2_arrivals :
    iter 124 18472978 = 1 ∧ iter 140 166256801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18472978 ↔ P 166256801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 18472978 = iter 139 166256801 := by
  decide +kernel
/-- Cell 3 at j = 4008: u = 11 + 4008*16 = 64139, B = 36944146, arrivals 111/111. -/
theorem cell3_arrivals :
    iter 111 36944146 = 1 ∧ iter 111 332497313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36944146 ↔ P 332497313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 101, value 11. -/
theorem cell3_meet : iter 101 36944146 = iter 101 332497313 := by
  decide +kernel
/-- Cell 4 at j = 4008: u = 19 + 4008*32 = 128275, B = 73886482, arrivals 215/112. -/
theorem cell4_arrivals :
    iter 215 73886482 = 1 ∧ iter 112 664978337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73886482 ↔ P 664978337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 73886482 ≠ iter k 664978337 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4008: u = 3 + 4008*64 = 256515, B = 147752722, arrivals 181/116. -/
theorem cell5_arrivals :
    iter 181 147752722 = 1 ∧ iter 116 1329774497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147752722 ↔ P 1329774497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 147752722 ≠ iter k 1329774497 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4008: u = 99 + 4008*128 = 513123, B = 295558930, arrivals 125/255. -/
theorem cell6_arrivals :
    iter 125 295558930 = 1 ∧ iter 255 2660030369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295558930 ↔ P 2660030369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 254, value 2. -/
theorem cell6_meet : iter 254 295558930 = iter 254 2660030369 := by
  decide +kernel
/-- Cell 7 at j = 4008: u = 35 + 4008*256 = 1026083, B = 591023890, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 591023890 = 1 ∧ iter 126 5319215009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591023890 ↔ P 5319215009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 59169125. -/
theorem cell7_meet : iter 16 591023890 = iter 16 5319215009 := by
  decide +kernel
/-- Cell 8 at j = 4008: u = 419 + 4008*512 = 2052515, B = 1182248722, arrivals 219/219. -/
theorem cell8_arrivals :
    iter 219 1182248722 = 1 ∧ iter 219 10640238497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1182248722 ↔ P 10640238497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 88768775. -/
theorem cell8_meet : iter 18 1182248722 = iter 18 10640238497 := by
  decide +kernel
/-- Cell 9 at j = 4008: u = 675 + 4008*1024 = 4104867, B = 2364403474, arrivals 147/147. -/
theorem cell9_arrivals :
    iter 147 2364403474 = 1 ∧ iter 147 21279631265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2364403474 ↔ P 21279631265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 252772913. -/
theorem cell9_meet : iter 27 2364403474 = iter 27 21279631265 := by
  decide +kernel
/-- Cell 10 at j = 4008: u = 163 + 4008*2048 = 8208547, B = 4728123154, arrivals 129/118. -/
theorem cell10_arrivals :
    iter 129 4728123154 = 1 ∧ iter 118 42553108385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4728123154 ↔ P 42553108385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4728123154 ≠ iter k 42553108385 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4008: u = 1187 + 4008*4096 = 16417955, B = 9456742162, arrivals 149/149. -/
theorem cell11_arrivals :
    iter 149 9456742162 = 1 ∧ iter 149 85110679457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9456742162 ↔ P 85110679457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 56166581. -/
theorem cell11_meet : iter 28 9456742162 = iter 28 85110679457 := by
  decide +kernel
/-- Cell 12 at j = 4008: u = 7331 + 4008*8192 = 32840867, B = 18916339474, arrivals 82/150. -/
theorem cell12_arrivals :
    iter 82 18916339474 = 1 ∧ iter 150 170247055265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18916339474 ↔ P 170247055265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 149, value 2. -/
theorem cell12_meet : iter 149 18916339474 = iter 149 170247055265 := by
  decide +kernel
/-- Cell 13 at j = 4008: u = 3235 + 4008*16384 = 65670307, B = 37826096914, arrivals 224/167. -/
theorem cell13_arrivals :
    iter 224 37826096914 = 1 ∧ iter 167 340434872225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37826096914 ↔ P 340434872225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37826096914 ≠ iter k 340434872225 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4008: u = 11427 + 4008*32768 = 131345571, B = 75655048978, arrivals 160/152. -/
theorem cell14_arrivals :
    iter 160 75655048978 = 1 ∧ iter 152 680895440801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75655048978 ↔ P 680895440801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 159, value 2. -/
theorem cell14_meet : iter 159 75655048978 = iter 159 680895440801 := by
  decide +kernel
/-- Cell 16 at j = 4008: u = 27811 + 4008*131072 = 525364387, B = 302609886994, arrivals 154/227. -/
theorem cell16_arrivals :
    iter 154 302609886994 = 1 ∧ iter 227 2723488982945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302609886994 ↔ P 2723488982945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 302609886994 ≠ iter k 2723488982945 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4008: u = 224419 + 4008*262144 = 1050897571, B = 605317000978, arrivals 155/190. -/
theorem cell17_arrivals :
    iter 155 605317000978 = 1 ∧ iter 190 5447853008801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605317000978 ↔ P 5447853008801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 605317000978 ≠ iter k 5447853008801 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4008: u = 93347 + 4008*524288 = 2101439651, B = 1210429239058, arrivals 156/172. -/
theorem cell18_arrivals :
    iter 156 1210429239058 = 1 ∧ iter 172 10893863151521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1210429239058 ↔ P 10893863151521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 171, value 2. -/
theorem cell18_meet : iter 171 1210429239058 = iter 171 10893863151521 := by
  decide +kernel
/-- Cell 28 at j = 4008: u = 409824419 + 4008*452984832 = 1815973031075, B = 1046000465899282, arrivals 272/272. -/
theorem cell28_arrivals :
    iter 272 1046000465899282 = 1 ∧ iter 272 9414004193093537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1046000465899282 ↔ P 9414004193093537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 48, value 116616415979. -/
theorem cell28_meet : iter 48 1046000465899282 = iter 48 9414004193093537 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 4008: [0, 1, 4, 5, 10, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4617298 ≠ iter k 41555681 ∧
    iter k 9235090 ≠ iter k 83115809 ∧
    iter k 73886482 ≠ iter k 664978337 ∧
    iter k 147752722 ≠ iter k 1329774497 ∧
    iter k 4728123154 ≠ iter k 42553108385 ∧
    iter k 37826096914 ≠ iter k 340434872225 ∧
    iter k 302609886994 ≠ iter k 2723488982945 ∧
    iter k 605317000978 ≠ iter k 5447853008801 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4008

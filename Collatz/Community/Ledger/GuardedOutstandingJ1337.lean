set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1337.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1337, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1337 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1337.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1337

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










/-- Cell 0 at j = 1337: u = 0 + 1337*2 = 2674, B = 1540306, arrivals 154/54. -/
theorem cell0_arrivals :
    iter 154 1540306 = 1 ∧ iter 54 13862753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1540306 ↔ P 13862753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 153, value 2. -/
theorem cell0_meet : iter 153 1540306 = iter 153 13862753 := by
  decide +kernel
/-- Cell 1 at j = 1337: u = 1 + 1337*4 = 5349, B = 3081106, arrivals 109/109. -/
theorem cell1_arrivals :
    iter 109 3081106 = 1 ∧ iter 109 27729953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3081106 ↔ P 27729953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 75, value 8930. -/
theorem cell1_meet : iter 75 3081106 = iter 75 27729953 := by
  decide +kernel
/-- Cell 2 at j = 1337: u = 7 + 1337*8 = 10703, B = 6165010, arrivals 129/140. -/
theorem cell2_arrivals :
    iter 129 6165010 = 1 ∧ iter 140 55485089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6165010 ↔ P 55485089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6165010 ≠ iter k 55485089 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1337: u = 11 + 1337*16 = 21403, B = 12328210, arrivals 111/92. -/
theorem cell3_arrivals :
    iter 111 12328210 = 1 ∧ iter 92 110953889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12328210 ↔ P 110953889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12328210 ≠ iter k 110953889 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1337: u = 19 + 1337*32 = 42803, B = 24654610, arrivals 126/126. -/
theorem cell4_arrivals :
    iter 126 24654610 = 1 ∧ iter 126 221891489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24654610 ↔ P 221891489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 47, value 148430. -/
theorem cell4_meet : iter 47 24654610 = iter 47 221891489 := by
  decide +kernel
/-- Cell 5 at j = 1337: u = 3 + 1337*64 = 85571, B = 49288978, arrivals 159/159. -/
theorem cell5_arrivals :
    iter 159 49288978 = 1 ∧ iter 159 443600801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49288978 ↔ P 443600801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 8892065. -/
theorem cell5_meet : iter 31 49288978 = iter 31 443600801 := by
  decide +kernel
/-- Cell 6 at j = 1337: u = 99 + 1337*128 = 171235, B = 98631442, arrivals 114/114. -/
theorem cell6_arrivals :
    iter 114 98631442 = 1 ∧ iter 114 887682977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98631442 ↔ P 887682977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 11108567. -/
theorem cell6_meet : iter 19 98631442 = iter 19 887682977 := by
  decide +kernel
/-- Cell 7 at j = 1337: u = 35 + 1337*256 = 342307, B = 197168914, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 197168914 = 1 ∧ iter 145 1774520225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197168914 ↔ P 1774520225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 29608733. -/
theorem cell7_meet : iter 17 197168914 = iter 17 1774520225 := by
  decide +kernel
/-- Cell 8 at j = 1337: u = 419 + 1337*512 = 684963, B = 394538770, arrivals 130/146. -/
theorem cell8_arrivals :
    iter 130 394538770 = 1 ∧ iter 146 3550848929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394538770 ↔ P 3550848929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 145, value 2. -/
theorem cell8_meet : iter 145 394538770 = iter 145 3550848929 := by
  decide +kernel
/-- Cell 9 at j = 1337: u = 675 + 1337*1024 = 1369763, B = 788983570, arrivals 163/63. -/
theorem cell9_arrivals :
    iter 163 788983570 = 1 ∧ iter 63 7100852129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 788983570 ↔ P 7100852129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 162, value 2. -/
theorem cell9_meet : iter 162 788983570 = iter 162 7100852129 := by
  decide +kernel
/-- Cell 10 at j = 1337: u = 163 + 1337*2048 = 2738339, B = 1577283346, arrivals 221/156. -/
theorem cell10_arrivals :
    iter 221 1577283346 = 1 ∧ iter 156 14195550113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1577283346 ↔ P 14195550113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1577283346 ≠ iter k 14195550113 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1337: u = 1187 + 1337*4096 = 5477539, B = 3155062546, arrivals 119/157. -/
theorem cell11_arrivals :
    iter 119 3155062546 = 1 ∧ iter 157 28395562913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3155062546 ↔ P 28395562913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 156, value 2. -/
theorem cell11_meet : iter 156 3155062546 = iter 156 28395562913 := by
  decide +kernel
/-- Cell 12 at j = 1337: u = 7331 + 1337*8192 = 10960035, B = 6312980242, arrivals 158/120. -/
theorem cell12_arrivals :
    iter 158 6312980242 = 1 ∧ iter 120 56816822177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6312980242 ↔ P 56816822177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 6312980242 = iter 157 56816822177 := by
  decide +kernel
/-- Cell 13 at j = 1337: u = 3235 + 1337*16384 = 21908643, B = 12619378450, arrivals 159/189. -/
theorem cell13_arrivals :
    iter 159 12619378450 = 1 ∧ iter 189 113574406049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12619378450 ↔ P 113574406049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 188, value 2. -/
theorem cell13_meet : iter 188 12619378450 = iter 188 113574406049 := by
  decide +kernel
/-- Cell 14 at j = 1337: u = 11427 + 1337*32768 = 43822243, B = 25241612050, arrivals 206/168. -/
theorem cell14_arrivals :
    iter 206 25241612050 = 1 ∧ iter 168 227174508449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25241612050 ↔ P 227174508449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 205, value 2. -/
theorem cell14_meet : iter 205 25241612050 = iter 205 227174508449 := by
  decide +kernel
/-- Cell 16 at j = 1337: u = 27811 + 1337*131072 = 175271075, B = 100956139282, arrivals 273/162. -/
theorem cell16_arrivals :
    iter 273 100956139282 = 1 ∧ iter 162 908605253537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100956139282 ↔ P 908605253537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 100956139282 ≠ iter k 908605253537 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1337: u = 224419 + 1337*262144 = 350710947, B = 202009505554, arrivals 190/155. -/
theorem cell17_arrivals :
    iter 190 202009505554 = 1 ∧ iter 155 1818085549985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202009505554 ↔ P 1818085549985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 202009505554 ≠ iter k 1818085549985 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1337: u = 93347 + 1337*524288 = 701066403, B = 403814248210, arrivals 164/156. -/
theorem cell18_arrivals :
    iter 164 403814248210 = 1 ∧ iter 156 3634328233889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403814248210 ↔ P 3634328233889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 163, value 2. -/
theorem cell18_meet : iter 163 403814248210 = iter 163 3634328233889 := by
  decide +kernel
/-- Cell 28 at j = 1337: u = 409824419 + 1337*452984832 = 606050544803, B = 349085113806610, arrivals 242/234. -/
theorem cell28_arrivals :
    iter 242 349085113806610 = 1 ∧ iter 234 3141766024259489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349085113806610 ↔ P 3141766024259489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 241, value 2. -/
theorem cell28_meet : iter 241 349085113806610 = iter 241 3141766024259489 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1337: [2, 3, 10, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6165010 ≠ iter k 55485089 ∧
    iter k 12328210 ≠ iter k 110953889 ∧
    iter k 1577283346 ≠ iter k 14195550113 ∧
    iter k 100956139282 ≠ iter k 908605253537 ∧
    iter k 202009505554 ≠ iter k 1818085549985 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1337

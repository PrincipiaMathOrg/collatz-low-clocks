set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 979.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 979, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 979 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 979.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ979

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










/-- Cell 0 at j = 979: u = 0 + 979*2 = 1958, B = 1127890, arrivals 136/74. -/
theorem cell0_arrivals :
    iter 136 1127890 = 1 ∧ iter 74 10151009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1127890 ↔ P 10151009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 135, value 2. -/
theorem cell0_meet : iter 135 1127890 = iter 135 10151009 := by
  decide +kernel
/-- Cell 1 at j = 979: u = 1 + 979*4 = 3917, B = 2256274, arrivals 61/107. -/
theorem cell1_arrivals :
    iter 61 2256274 = 1 ∧ iter 107 20306465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2256274 ↔ P 20306465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 106, value 2. -/
theorem cell1_meet : iter 106 2256274 = iter 106 20306465 := by
  decide +kernel
/-- Cell 2 at j = 979: u = 7 + 979*8 = 7839, B = 4515346, arrivals 108/100. -/
theorem cell2_arrivals :
    iter 108 4515346 = 1 ∧ iter 100 40638113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4515346 ↔ P 40638113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 107, value 2. -/
theorem cell2_meet : iter 107 4515346 = iter 107 40638113 := by
  decide +kernel
/-- Cell 3 at j = 979: u = 11 + 979*16 = 15675, B = 9028882, arrivals 93/101. -/
theorem cell3_arrivals :
    iter 93 9028882 = 1 ∧ iter 101 81259937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9028882 ↔ P 81259937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 100, value 2. -/
theorem cell3_meet : iter 100 9028882 = iter 100 81259937 := by
  decide +kernel
/-- Cell 4 at j = 979: u = 19 + 979*32 = 31347, B = 18055954, arrivals 110/205. -/
theorem cell4_arrivals :
    iter 110 18055954 = 1 ∧ iter 205 162503585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18055954 ↔ P 162503585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18055954 ≠ iter k 162503585 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 979: u = 3 + 979*64 = 62659, B = 36091666, arrivals 187/79. -/
theorem cell5_arrivals :
    iter 187 36091666 = 1 ∧ iter 79 324824993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36091666 ↔ P 324824993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 186, value 2. -/
theorem cell5_meet : iter 186 36091666 = iter 186 324824993 := by
  decide +kernel
/-- Cell 6 at j = 979: u = 99 + 979*128 = 125411, B = 72236818, arrivals 80/80. -/
theorem cell6_arrivals :
    iter 80 72236818 = 1 ∧ iter 80 650131361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72236818 ↔ P 650131361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 57, value 11468. -/
theorem cell6_meet : iter 57 72236818 = iter 57 650131361 := by
  decide +kernel
/-- Cell 7 at j = 979: u = 35 + 979*256 = 250659, B = 144379666, arrivals 81/81. -/
theorem cell7_arrivals :
    iter 81 144379666 = 1 ∧ iter 81 1299416993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144379666 ↔ P 1299416993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 48783161. -/
theorem cell7_meet : iter 19 144379666 = iter 19 1299416993 := by
  decide +kernel
/-- Cell 8 at j = 979: u = 419 + 979*512 = 501667, B = 288960274, arrivals 98/82. -/
theorem cell8_arrivals :
    iter 98 288960274 = 1 ∧ iter 82 2600642465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288960274 ↔ P 2600642465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 97, value 2. -/
theorem cell8_meet : iter 97 288960274 = iter 97 2600642465 := by
  decide +kernel
/-- Cell 9 at j = 979: u = 675 + 979*1024 = 1003171, B = 577826578, arrivals 99/183. -/
theorem cell9_arrivals :
    iter 99 577826578 = 1 ∧ iter 183 5200439201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577826578 ↔ P 5200439201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 182, value 2. -/
theorem cell9_meet : iter 182 577826578 = iter 182 5200439201 := by
  decide +kernel
/-- Cell 10 at j = 979: u = 163 + 979*2048 = 2005155, B = 1154969362, arrivals 146/146. -/
theorem cell10_arrivals :
    iter 146 1154969362 = 1 ∧ iter 146 10394724257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1154969362 ↔ P 10394724257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 74, value 27533. -/
theorem cell10_meet : iter 74 1154969362 = iter 74 10394724257 := by
  decide +kernel
/-- Cell 11 at j = 979: u = 1187 + 979*4096 = 4011171, B = 2310434578, arrivals 101/185. -/
theorem cell11_arrivals :
    iter 101 2310434578 = 1 ∧ iter 185 20793911201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2310434578 ↔ P 20793911201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 184, value 2. -/
theorem cell11_meet : iter 184 2310434578 = iter 184 20793911201 := by
  decide +kernel
/-- Cell 12 at j = 979: u = 7331 + 979*8192 = 8027299, B = 4623724306, arrivals 110/118. -/
theorem cell12_arrivals :
    iter 110 4623724306 = 1 ∧ iter 118 41613518753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4623724306 ↔ P 41613518753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 117, value 2. -/
theorem cell12_meet : iter 117 4623724306 = iter 117 41613518753 := by
  decide +kernel
/-- Cell 13 at j = 979: u = 3235 + 979*16384 = 16043171, B = 9240866578, arrivals 203/214. -/
theorem cell13_arrivals :
    iter 203 9240866578 = 1 ∧ iter 214 83167799201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9240866578 ↔ P 83167799201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9240866578 ≠ iter k 83167799201 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 979: u = 11427 + 979*32768 = 32091299, B = 18484588306, arrivals 185/120. -/
theorem cell14_arrivals :
    iter 185 18484588306 = 1 ∧ iter 120 166361294753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18484588306 ↔ P 166361294753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 18484588306 ≠ iter k 166361294753 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 979: u = 27811 + 979*131072 = 128347299, B = 73928044306, arrivals 90/90. -/
theorem cell16_arrivals :
    iter 90 73928044306 = 1 ∧ iter 90 665352398753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73928044306 ↔ P 665352398753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 329311514. -/
theorem cell16_meet : iter 30 73928044306 = iter 30 665352398753 := by
  decide +kernel
/-- Cell 17 at j = 979: u = 224419 + 979*262144 = 256863395, B = 147953315602, arrivals 245/91. -/
theorem cell17_arrivals :
    iter 245 147953315602 = 1 ∧ iter 91 1331579840417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147953315602 ↔ P 1331579840417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 244, value 2. -/
theorem cell17_meet : iter 244 147953315602 = iter 244 1331579840417 := by
  decide +kernel
/-- Cell 18 at j = 979: u = 93347 + 979*524288 = 513371299, B = 295701868306, arrivals 92/162. -/
theorem cell18_arrivals :
    iter 92 295701868306 = 1 ∧ iter 162 2661316814753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295701868306 ↔ P 2661316814753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 161, value 2. -/
theorem cell18_meet : iter 161 295701868306 = iter 161 2661316814753 := by
  decide +kernel
/-- Cell 28 at j = 979: u = 409824419 + 979*452984832 = 443881974947, B = 255676017569554, arrivals 216/224. -/
theorem cell28_arrivals :
    iter 216 255676017569554 = 1 ∧ iter 224 2301084158125985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255676017569554 ↔ P 2301084158125985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 223, value 2. -/
theorem cell28_meet : iter 223 255676017569554 = iter 223 2301084158125985 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 979: [4, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18055954 ≠ iter k 162503585 ∧
    iter k 9240866578 ≠ iter k 83167799201 ∧
    iter k 18484588306 ≠ iter k 166361294753 :=
  ⟨cell4_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ979

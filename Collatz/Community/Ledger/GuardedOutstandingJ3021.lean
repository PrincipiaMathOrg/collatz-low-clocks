set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3021.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3021, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3021 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3021.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3021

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










/-- Cell 0 at j = 3021: u = 0 + 3021*2 = 6042, B = 3480274, arrivals 98/117. -/
theorem cell0_arrivals :
    iter 98 3480274 = 1 ∧ iter 117 31322465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3480274 ↔ P 31322465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3480274 ≠ iter k 31322465 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3021: u = 1 + 3021*4 = 12085, B = 6961042, arrivals 107/164. -/
theorem cell1_arrivals :
    iter 107 6961042 = 1 ∧ iter 164 62649377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6961042 ↔ P 62649377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6961042 ≠ iter k 62649377 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3021: u = 7 + 3021*8 = 24175, B = 13924882, arrivals 70/70. -/
theorem cell2_arrivals :
    iter 70 13924882 = 1 ∧ iter 70 125323937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13924882 ↔ P 125323937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 35, value 52337. -/
theorem cell2_meet : iter 35 13924882 = iter 35 125323937 := by
  decide +kernel
/-- Cell 3 at j = 3021: u = 11 + 3021*16 = 48347, B = 27847954, arrivals 136/136. -/
theorem cell3_arrivals :
    iter 136 27847954 = 1 ∧ iter 136 250631585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27847954 ↔ P 250631585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 79, value 45380. -/
theorem cell3_meet : iter 79 27847954 = iter 79 250631585 := by
  decide +kernel
/-- Cell 4 at j = 3021: u = 19 + 3021*32 = 96691, B = 55694098, arrivals 121/159. -/
theorem cell4_arrivals :
    iter 121 55694098 = 1 ∧ iter 159 501246881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55694098 ↔ P 501246881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 55694098 = iter 158 501246881 := by
  decide +kernel
/-- Cell 5 at j = 3021: u = 3 + 3021*64 = 193347, B = 111367954, arrivals 122/233. -/
theorem cell5_arrivals :
    iter 122 111367954 = 1 ∧ iter 233 1002311585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111367954 ↔ P 1002311585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 111367954 ≠ iter k 1002311585 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3021: u = 99 + 3021*128 = 386787, B = 222789394, arrivals 112/215. -/
theorem cell6_arrivals :
    iter 112 222789394 = 1 ∧ iter 215 2005104545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222789394 ↔ P 2005104545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 222789394 ≠ iter k 2005104545 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3021: u = 35 + 3021*256 = 773411, B = 445484818, arrivals 159/105. -/
theorem cell7_arrivals :
    iter 159 445484818 = 1 ∧ iter 105 4009363361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445484818 ↔ P 4009363361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 158, value 2. -/
theorem cell7_meet : iter 158 445484818 = iter 158 4009363361 := by
  decide +kernel
/-- Cell 8 at j = 3021: u = 419 + 3021*512 = 1547171, B = 891170578, arrivals 152/144. -/
theorem cell8_arrivals :
    iter 152 891170578 = 1 ∧ iter 144 8020535201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 891170578 ↔ P 8020535201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 151, value 2. -/
theorem cell8_meet : iter 151 891170578 = iter 151 8020535201 := by
  decide +kernel
/-- Cell 9 at j = 3021: u = 675 + 3021*1024 = 3094179, B = 1782247186, arrivals 134/142. -/
theorem cell9_arrivals :
    iter 134 1782247186 = 1 ∧ iter 142 16040224673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1782247186 ↔ P 16040224673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 141, value 2. -/
theorem cell9_meet : iter 141 1782247186 = iter 141 16040224673 := by
  decide +kernel
/-- Cell 10 at j = 3021: u = 163 + 3021*2048 = 6187171, B = 3563810578, arrivals 146/238. -/
theorem cell10_arrivals :
    iter 146 3563810578 = 1 ∧ iter 238 32074295201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3563810578 ↔ P 32074295201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 237, value 2. -/
theorem cell10_meet : iter 237 3563810578 = iter 237 32074295201 := by
  decide +kernel
/-- Cell 11 at j = 3021: u = 1187 + 3021*4096 = 12375203, B = 7128117010, arrivals 128/174. -/
theorem cell11_arrivals :
    iter 128 7128117010 = 1 ∧ iter 174 64153053089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7128117010 ↔ P 64153053089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 173, value 2. -/
theorem cell11_meet : iter 173 7128117010 = iter 173 64153053089 := by
  decide +kernel
/-- Cell 12 at j = 3021: u = 7331 + 3021*8192 = 24755363, B = 14259089170, arrivals 156/118. -/
theorem cell12_arrivals :
    iter 156 14259089170 = 1 ∧ iter 118 128331802529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14259089170 ↔ P 128331802529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 155, value 2. -/
theorem cell12_meet : iter 155 14259089170 = iter 155 128331802529 := by
  decide +kernel
/-- Cell 13 at j = 3021: u = 3235 + 3021*16384 = 49499299, B = 28511596306, arrivals 149/119. -/
theorem cell13_arrivals :
    iter 149 28511596306 = 1 ∧ iter 119 256604366753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28511596306 ↔ P 256604366753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 148, value 2. -/
theorem cell13_meet : iter 148 28511596306 = iter 148 256604366753 := by
  decide +kernel
/-- Cell 14 at j = 3021: u = 11427 + 3021*32768 = 99003555, B = 57026047762, arrivals 147/231. -/
theorem cell14_arrivals :
    iter 147 57026047762 = 1 ∧ iter 231 513234429857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57026047762 ↔ P 513234429857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 230, value 2. -/
theorem cell14_meet : iter 230 57026047762 = iter 230 513234429857 := by
  decide +kernel
/-- Cell 16 at j = 3021: u = 27811 + 3021*131072 = 395996323, B = 228093882130, arrivals 168/149. -/
theorem cell16_arrivals :
    iter 168 228093882130 = 1 ∧ iter 149 2052844939169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228093882130 ↔ P 2052844939169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 228093882130 ≠ iter k 2052844939169 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3021: u = 224419 + 3021*262144 = 792161443, B = 456284991250, arrivals 134/153. -/
theorem cell17_arrivals :
    iter 134 456284991250 = 1 ∧ iter 153 4106564921249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456284991250 ↔ P 4106564921249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 456284991250 ≠ iter k 4106564921249 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3021: u = 93347 + 3021*524288 = 1583967395, B = 912365219602, arrivals 135/265. -/
theorem cell18_arrivals :
    iter 135 912365219602 = 1 ∧ iter 265 8211286976417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 912365219602 ↔ P 8211286976417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 264, value 2. -/
theorem cell18_meet : iter 264 912365219602 = iter 264 8211286976417 := by
  decide +kernel
/-- Cell 28 at j = 3021: u = 409824419 + 3021*452984832 = 1368877001891, B = 788473153089298, arrivals 129/316. -/
theorem cell28_arrivals :
    iter 129 788473153089298 = 1 ∧ iter 316 7096258377803681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 788473153089298 ↔ P 7096258377803681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 788473153089298 ≠ iter k 7096258377803681 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3021: [0, 1, 5, 6, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3480274 ≠ iter k 31322465 ∧
    iter k 6961042 ≠ iter k 62649377 ∧
    iter k 111367954 ≠ iter k 1002311585 ∧
    iter k 222789394 ≠ iter k 2005104545 ∧
    iter k 228093882130 ≠ iter k 2052844939169 ∧
    iter k 456284991250 ≠ iter k 4106564921249 ∧
    iter k 788473153089298 ≠ iter k 7096258377803681 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3021

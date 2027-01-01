set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 229.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 229, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 229 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 229.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ229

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










/-- Cell 0 at j = 229: u = 0 + 229*2 = 458, B = 263890, arrivals 115/115. -/
theorem cell0_arrivals :
    iter 115 263890 = 1 ∧ iter 115 2375009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263890 ↔ P 2375009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 77, value 1721. -/
theorem cell0_meet : iter 77 263890 = iter 77 2375009 := by
  decide +kernel
/-- Cell 1 at j = 229: u = 1 + 229*4 = 917, B = 528274, arrivals 54/108. -/
theorem cell1_arrivals :
    iter 54 528274 = 1 ∧ iter 108 4754465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528274 ↔ P 4754465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 107, value 2. -/
theorem cell1_meet : iter 107 528274 = iter 107 4754465 := by
  decide +kernel
/-- Cell 2 at j = 229: u = 7 + 229*8 = 1839, B = 1059346, arrivals 120/128. -/
theorem cell2_arrivals :
    iter 120 1059346 = 1 ∧ iter 128 9534113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1059346 ↔ P 9534113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 127, value 2. -/
theorem cell2_meet : iter 127 1059346 = iter 127 9534113 := by
  decide +kernel
/-- Cell 3 at j = 229: u = 11 + 229*16 = 3675, B = 2116882, arrivals 102/102. -/
theorem cell3_arrivals :
    iter 102 2116882 = 1 ∧ iter 102 19051937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2116882 ↔ P 19051937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 254603. -/
theorem cell3_meet : iter 30 2116882 = iter 30 19051937 := by
  decide +kernel
/-- Cell 4 at j = 229: u = 19 + 229*32 = 7347, B = 4231954, arrivals 87/73. -/
theorem cell4_arrivals :
    iter 87 4231954 = 1 ∧ iter 73 38087585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4231954 ↔ P 38087585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 86, value 2. -/
theorem cell4_meet : iter 86 4231954 = iter 86 38087585 := by
  decide +kernel
/-- Cell 5 at j = 229: u = 3 + 229*64 = 14659, B = 8443666, arrivals 88/185. -/
theorem cell5_arrivals :
    iter 88 8443666 = 1 ∧ iter 185 75992993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8443666 ↔ P 75992993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 8443666 ≠ iter k 75992993 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 229: u = 99 + 229*128 = 29411, B = 16940818, arrivals 59/159. -/
theorem cell6_arrivals :
    iter 59 16940818 = 1 ∧ iter 159 152467361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16940818 ↔ P 152467361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 158, value 2. -/
theorem cell6_meet : iter 158 16940818 = iter 158 152467361 := by
  decide +kernel
/-- Cell 7 at j = 229: u = 35 + 229*256 = 58659, B = 33787666, arrivals 95/160. -/
theorem cell7_arrivals :
    iter 95 33787666 = 1 ∧ iter 160 304088993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33787666 ↔ P 304088993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 33787666 ≠ iter k 304088993 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 229: u = 419 + 229*512 = 117667, B = 67776274, arrivals 77/180. -/
theorem cell8_arrivals :
    iter 77 67776274 = 1 ∧ iter 180 609986465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67776274 ↔ P 609986465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 67776274 ≠ iter k 609986465 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 229: u = 675 + 229*1024 = 235171, B = 135458578, arrivals 181/124. -/
theorem cell9_arrivals :
    iter 181 135458578 = 1 ∧ iter 124 1219127201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135458578 ↔ P 1219127201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 135458578 ≠ iter k 1219127201 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 229: u = 163 + 229*2048 = 469155, B = 270233362, arrivals 125/98. -/
theorem cell10_arrivals :
    iter 125 270233362 = 1 ∧ iter 98 2432100257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270233362 ↔ P 2432100257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 270233362 ≠ iter k 2432100257 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 229: u = 1187 + 229*4096 = 939171, B = 540962578, arrivals 118/126. -/
theorem cell11_arrivals :
    iter 118 540962578 = 1 ∧ iter 126 4868663201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540962578 ↔ P 4868663201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 125, value 2. -/
theorem cell11_meet : iter 125 540962578 = iter 125 4868663201 := by
  decide +kernel
/-- Cell 12 at j = 229: u = 7331 + 229*8192 = 1883299, B = 1084780306, arrivals 138/130. -/
theorem cell12_arrivals :
    iter 138 1084780306 = 1 ∧ iter 130 9763022753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1084780306 ↔ P 9763022753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 137, value 2. -/
theorem cell12_meet : iter 137 1084780306 = iter 137 9763022753 := by
  decide +kernel
/-- Cell 13 at j = 229: u = 3235 + 229*16384 = 3755171, B = 2162978578, arrivals 112/82. -/
theorem cell13_arrivals :
    iter 112 2162978578 = 1 ∧ iter 82 19466807201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2162978578 ↔ P 19466807201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 111, value 2. -/
theorem cell13_meet : iter 111 2162978578 = iter 111 19466807201 := by
  decide +kernel
/-- Cell 14 at j = 229: u = 11427 + 229*32768 = 7515299, B = 4328812306, arrivals 197/197. -/
theorem cell14_arrivals :
    iter 197 4328812306 = 1 ∧ iter 197 38959310753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4328812306 ↔ P 38959310753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 54, value 16491701. -/
theorem cell14_meet : iter 54 4328812306 = iter 54 38959310753 := by
  decide +kernel
/-- Cell 16 at j = 229: u = 27811 + 229*131072 = 30043299, B = 17304940306, arrivals 85/161. -/
theorem cell16_arrivals :
    iter 85 17304940306 = 1 ∧ iter 161 155744462753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17304940306 ↔ P 155744462753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 160, value 2. -/
theorem cell16_meet : iter 160 17304940306 = iter 160 155744462753 := by
  decide +kernel
/-- Cell 17 at j = 229: u = 224419 + 229*262144 = 60255395, B = 34707107602, arrivals 143/105. -/
theorem cell17_arrivals :
    iter 143 34707107602 = 1 ∧ iter 105 312363968417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34707107602 ↔ P 312363968417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 142, value 2. -/
theorem cell17_meet : iter 142 34707107602 = iter 142 312363968417 := by
  decide +kernel
/-- Cell 18 at j = 229: u = 93347 + 229*524288 = 120155299, B = 69209452306, arrivals 228/190. -/
theorem cell18_arrivals :
    iter 228 69209452306 = 1 ∧ iter 190 622885070753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69209452306 ↔ P 622885070753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 227, value 2. -/
theorem cell18_meet : iter 227 69209452306 = iter 227 622885070753 := by
  decide +kernel
/-- Cell 28 at j = 229: u = 409824419 + 229*452984832 = 104143350947, B = 59986570145554, arrivals 195/271. -/
theorem cell28_arrivals :
    iter 195 59986570145554 = 1 ∧ iter 271 539879131309985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59986570145554 ↔ P 539879131309985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 270, value 2. -/
theorem cell28_meet : iter 270 59986570145554 = iter 270 539879131309985 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 229: [5, 7, 8, 9, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8443666 ≠ iter k 75992993 ∧
    iter k 33787666 ≠ iter k 304088993 ∧
    iter k 67776274 ≠ iter k 609986465 ∧
    iter k 135458578 ≠ iter k 1219127201 ∧
    iter k 270233362 ≠ iter k 2432100257 :=
  ⟨cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ229

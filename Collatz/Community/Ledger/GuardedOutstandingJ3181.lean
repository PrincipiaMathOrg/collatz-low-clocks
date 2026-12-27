set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3181.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3181, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3181 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3181.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3181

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










/-- Cell 0 at j = 3181: u = 0 + 3181*2 = 6362, B = 3664594, arrivals 171/68. -/
theorem cell0_arrivals :
    iter 171 3664594 = 1 ∧ iter 68 32981345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3664594 ↔ P 32981345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3664594 ≠ iter k 32981345 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3181: u = 1 + 3181*4 = 12725, B = 7329682, arrivals 153/172. -/
theorem cell1_arrivals :
    iter 153 7329682 = 1 ∧ iter 172 65967137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7329682 ↔ P 65967137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7329682 ≠ iter k 65967137 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3181: u = 7 + 3181*8 = 25455, B = 14662162, arrivals 154/146. -/
theorem cell2_arrivals :
    iter 154 14662162 = 1 ∧ iter 146 131959457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14662162 ↔ P 131959457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 14662162 = iter 153 131959457 := by
  decide +kernel
/-- Cell 3 at j = 3181: u = 11 + 3181*16 = 50907, B = 29322514, arrivals 239/174. -/
theorem cell3_arrivals :
    iter 239 29322514 = 1 ∧ iter 174 263902625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29322514 ↔ P 263902625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29322514 ≠ iter k 263902625 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3181: u = 19 + 3181*32 = 101811, B = 58643218, arrivals 156/156. -/
theorem cell4_arrivals :
    iter 156 58643218 = 1 ∧ iter 156 527788961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58643218 ↔ P 527788961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 70, value 830. -/
theorem cell4_meet : iter 70 58643218 = iter 70 527788961 := by
  decide +kernel
/-- Cell 5 at j = 3181: u = 3 + 3181*64 = 203587, B = 117266194, arrivals 203/165. -/
theorem cell5_arrivals :
    iter 203 117266194 = 1 ∧ iter 165 1055395745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117266194 ↔ P 1055395745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 202, value 2. -/
theorem cell5_meet : iter 202 117266194 = iter 202 1055395745 := by
  decide +kernel
/-- Cell 6 at j = 3181: u = 99 + 3181*128 = 407267, B = 234585874, arrivals 150/169. -/
theorem cell6_arrivals :
    iter 150 234585874 = 1 ∧ iter 169 2111272865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234585874 ↔ P 2111272865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 234585874 ≠ iter k 2111272865 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3181: u = 35 + 3181*256 = 814371, B = 469077778, arrivals 159/75. -/
theorem cell7_arrivals :
    iter 159 469077778 = 1 ∧ iter 75 4221700001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469077778 ↔ P 4221700001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 158, value 2. -/
theorem cell7_meet : iter 158 469077778 = iter 158 4221700001 := by
  decide +kernel
/-- Cell 8 at j = 3181: u = 419 + 3181*512 = 1629091, B = 938356498, arrivals 84/152. -/
theorem cell8_arrivals :
    iter 84 938356498 = 1 ∧ iter 152 8445208481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 938356498 ↔ P 8445208481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 151, value 2. -/
theorem cell8_meet : iter 151 938356498 = iter 151 8445208481 := by
  decide +kernel
/-- Cell 9 at j = 3181: u = 675 + 3181*1024 = 3258019, B = 1876619026, arrivals 161/180. -/
theorem cell9_arrivals :
    iter 161 1876619026 = 1 ∧ iter 180 16889571233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1876619026 ↔ P 16889571233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1876619026 ≠ iter k 16889571233 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3181: u = 163 + 3181*2048 = 6514851, B = 3752554258, arrivals 162/227. -/
theorem cell10_arrivals :
    iter 162 3752554258 = 1 ∧ iter 227 33772988321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3752554258 ↔ P 33772988321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3752554258 ≠ iter k 33772988321 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3181: u = 1187 + 3181*4096 = 13030563, B = 7505604370, arrivals 228/228. -/
theorem cell11_arrivals :
    iter 228 7505604370 = 1 ∧ iter 228 67550439329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7505604370 ↔ P 67550439329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 507773063. -/
theorem cell11_meet : iter 34 7505604370 = iter 34 67550439329 := by
  decide +kernel
/-- Cell 12 at j = 3181: u = 7331 + 3181*8192 = 26066083, B = 15014063890, arrivals 248/156. -/
theorem cell12_arrivals :
    iter 248 15014063890 = 1 ∧ iter 156 135126575009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15014063890 ↔ P 135126575009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 247, value 2. -/
theorem cell12_meet : iter 247 15014063890 = iter 247 135126575009 := by
  decide +kernel
/-- Cell 13 at j = 3181: u = 3235 + 3181*16384 = 52120739, B = 30021545746, arrivals 184/157. -/
theorem cell13_arrivals :
    iter 184 30021545746 = 1 ∧ iter 157 270193911713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30021545746 ↔ P 270193911713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30021545746 ≠ iter k 270193911713 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3181: u = 11427 + 3181*32768 = 104246435, B = 60045946642, arrivals 155/158. -/
theorem cell14_arrivals :
    iter 155 60045946642 = 1 ∧ iter 158 540413519777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60045946642 ↔ P 540413519777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 60045946642 ≠ iter k 540413519777 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3181: u = 27811 + 3181*131072 = 416967843, B = 240173477650, arrivals 214/179. -/
theorem cell16_arrivals :
    iter 214 240173477650 = 1 ∧ iter 179 2161561298849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240173477650 ↔ P 2161561298849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 240173477650 ≠ iter k 2161561298849 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3181: u = 224419 + 3181*262144 = 834104483, B = 480444182290, arrivals 234/180. -/
theorem cell17_arrivals :
    iter 234 480444182290 = 1 ∧ iter 180 4323997640609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480444182290 ↔ P 4323997640609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 233, value 2. -/
theorem cell17_meet : iter 233 480444182290 = iter 233 4323997640609 := by
  decide +kernel
/-- Cell 18 at j = 3181: u = 93347 + 3181*524288 = 1667853475, B = 960683601682, arrivals 216/216. -/
theorem cell18_arrivals :
    iter 216 960683601682 = 1 ∧ iter 216 8646152415137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 960683601682 ↔ P 8646152415137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 38. -/
theorem cell18_meet : iter 201 960683601682 = iter 201 8646152415137 := by
  decide +kernel
/-- Cell 28 at j = 3181: u = 409824419 + 3181*452984832 = 1441354575011, B = 830220235206418, arrivals 137/286. -/
theorem cell28_arrivals :
    iter 137 830220235206418 = 1 ∧ iter 286 7471982116857761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 830220235206418 ↔ P 7471982116857761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 830220235206418 ≠ iter k 7471982116857761 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3181: [0, 1, 3, 6, 9, 10, 13, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3664594 ≠ iter k 32981345 ∧
    iter k 7329682 ≠ iter k 65967137 ∧
    iter k 29322514 ≠ iter k 263902625 ∧
    iter k 234585874 ≠ iter k 2111272865 ∧
    iter k 1876619026 ≠ iter k 16889571233 ∧
    iter k 3752554258 ≠ iter k 33772988321 ∧
    iter k 30021545746 ≠ iter k 270193911713 ∧
    iter k 60045946642 ≠ iter k 540413519777 ∧
    iter k 240173477650 ≠ iter k 2161561298849 ∧
    iter k 830220235206418 ≠ iter k 7471982116857761 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3181

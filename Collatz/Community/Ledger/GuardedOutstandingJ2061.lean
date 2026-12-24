set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2061.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2061, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2061 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2061.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2061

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










/-- Cell 0 at j = 2061: u = 0 + 2061*2 = 4122, B = 2374354, arrivals 69/99. -/
theorem cell0_arrivals :
    iter 69 2374354 = 1 ∧ iter 99 21369185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2374354 ↔ P 21369185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 98, value 2. -/
theorem cell0_meet : iter 98 2374354 = iter 98 21369185 := by
  decide +kernel
/-- Cell 1 at j = 2061: u = 1 + 2061*4 = 8245, B = 4749202, arrivals 108/84. -/
theorem cell1_arrivals :
    iter 108 4749202 = 1 ∧ iter 84 42742817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4749202 ↔ P 42742817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 107, value 2. -/
theorem cell1_meet : iter 107 4749202 = iter 107 42742817 := by
  decide +kernel
/-- Cell 2 at j = 2061: u = 7 + 2061*8 = 16495, B = 9501202, arrivals 71/212. -/
theorem cell2_arrivals :
    iter 71 9501202 = 1 ∧ iter 212 85510817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9501202 ↔ P 85510817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9501202 ≠ iter k 85510817 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2061: u = 11 + 2061*16 = 32987, B = 19000594, arrivals 91/148. -/
theorem cell3_arrivals :
    iter 91 19000594 = 1 ∧ iter 148 171005345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19000594 ↔ P 171005345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19000594 ≠ iter k 171005345 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2061: u = 19 + 2061*32 = 65971, B = 37999378, arrivals 87/203. -/
theorem cell4_arrivals :
    iter 87 37999378 = 1 ∧ iter 203 341994401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37999378 ↔ P 341994401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 202, value 2. -/
theorem cell4_meet : iter 202 37999378 = iter 202 341994401 := by
  decide +kernel
/-- Cell 5 at j = 2061: u = 3 + 2061*64 = 131907, B = 75978514, arrivals 177/158. -/
theorem cell5_arrivals :
    iter 177 75978514 = 1 ∧ iter 158 683806625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75978514 ↔ P 683806625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 75978514 ≠ iter k 683806625 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2061: u = 99 + 2061*128 = 263907, B = 152010514, arrivals 189/89. -/
theorem cell6_arrivals :
    iter 189 152010514 = 1 ∧ iter 89 1368094625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152010514 ↔ P 1368094625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 188, value 2. -/
theorem cell6_meet : iter 188 152010514 = iter 188 1368094625 := by
  decide +kernel
/-- Cell 7 at j = 2061: u = 35 + 2061*256 = 527651, B = 303927058, arrivals 122/198. -/
theorem cell7_arrivals :
    iter 122 303927058 = 1 ∧ iter 198 2735343521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303927058 ↔ P 2735343521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 197, value 2. -/
theorem cell7_meet : iter 197 303927058 = iter 197 2735343521 := by
  decide +kernel
/-- Cell 8 at j = 2061: u = 419 + 2061*512 = 1055651, B = 608055058, arrivals 123/245. -/
theorem cell8_arrivals :
    iter 123 608055058 = 1 ∧ iter 245 5472495521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608055058 ↔ P 5472495521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 244, value 2. -/
theorem cell8_meet : iter 244 608055058 = iter 244 5472495521 := by
  decide +kernel
/-- Cell 9 at j = 2061: u = 675 + 2061*1024 = 2111139, B = 1216016146, arrivals 124/219. -/
theorem cell9_arrivals :
    iter 124 1216016146 = 1 ∧ iter 219 10944145313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1216016146 ↔ P 10944145313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1216016146 ≠ iter k 10944145313 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2061: u = 163 + 2061*2048 = 4221091, B = 2431348498, arrivals 144/163. -/
theorem cell10_arrivals :
    iter 144 2431348498 = 1 ∧ iter 163 21882136481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2431348498 ↔ P 21882136481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2431348498 ≠ iter k 21882136481 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2061: u = 1187 + 2061*4096 = 8443043, B = 4863192850, arrivals 164/202. -/
theorem cell11_arrivals :
    iter 164 4863192850 = 1 ∧ iter 202 43768735649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4863192850 ↔ P 43768735649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 201, value 2. -/
theorem cell11_meet : iter 201 4863192850 = iter 201 43768735649 := by
  decide +kernel
/-- Cell 12 at j = 2061: u = 7331 + 2061*8192 = 16891043, B = 9729240850, arrivals 211/195. -/
theorem cell12_arrivals :
    iter 211 9729240850 = 1 ∧ iter 195 87563167649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9729240850 ↔ P 87563167649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 210, value 2. -/
theorem cell12_meet : iter 210 9729240850 = iter 210 87563167649 := by
  decide +kernel
/-- Cell 13 at j = 2061: u = 3235 + 2061*16384 = 33770659, B = 19451899666, arrivals 128/166. -/
theorem cell13_arrivals :
    iter 128 19451899666 = 1 ∧ iter 166 175067096993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19451899666 ↔ P 175067096993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 165, value 2. -/
theorem cell13_meet : iter 165 19451899666 = iter 165 175067096993 := by
  decide +kernel
/-- Cell 14 at j = 2061: u = 11427 + 2061*32768 = 67546275, B = 38906654482, arrivals 205/289. -/
theorem cell14_arrivals :
    iter 205 38906654482 = 1 ∧ iter 289 350159890337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38906654482 ↔ P 350159890337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 288, value 2. -/
theorem cell14_meet : iter 288 38906654482 = iter 288 350159890337 := by
  decide +kernel
/-- Cell 16 at j = 2061: u = 27811 + 2061*131072 = 270167203, B = 155616309010, arrivals 99/99. -/
theorem cell16_arrivals :
    iter 99 155616309010 = 1 ∧ iter 99 1400546781089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155616309010 ↔ P 1400546781089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 49, value 2891558. -/
theorem cell16_meet : iter 49 155616309010 = iter 49 1400546781089 := by
  decide +kernel
/-- Cell 17 at j = 2061: u = 224419 + 2061*262144 = 540503203, B = 311329845010, arrivals 208/208. -/
theorem cell17_arrivals :
    iter 208 311329845010 = 1 ∧ iter 208 2801968605089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311329845010 ↔ P 2801968605089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 100, value 58772. -/
theorem cell17_meet : iter 100 311329845010 = iter 100 2801968605089 := by
  decide +kernel
/-- Cell 18 at j = 2061: u = 93347 + 2061*524288 = 1080650915, B = 622454927122, arrivals 133/171. -/
theorem cell18_arrivals :
    iter 133 622454927122 = 1 ∧ iter 171 5602094344097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 622454927122 ↔ P 5602094344097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 170, value 2. -/
theorem cell18_meet : iter 170 622454927122 = iter 170 5602094344097 := by
  decide +kernel
/-- Cell 28 at j = 2061: u = 409824419 + 2061*452984832 = 934011563171, B = 537990660386578, arrivals 260/290. -/
theorem cell28_arrivals :
    iter 260 537990660386578 = 1 ∧ iter 290 4841915943479201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537990660386578 ↔ P 4841915943479201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 289, value 2. -/
theorem cell28_meet : iter 289 537990660386578 = iter 289 4841915943479201 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2061: [2, 3, 5, 9, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9501202 ≠ iter k 85510817 ∧
    iter k 19000594 ≠ iter k 171005345 ∧
    iter k 75978514 ≠ iter k 683806625 ∧
    iter k 1216016146 ≠ iter k 10944145313 ∧
    iter k 2431348498 ≠ iter k 21882136481 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ2061

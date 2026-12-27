set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1140.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1140, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1140 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1140.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1140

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










/-- Cell 0 at j = 1140: u = 0 + 1140*2 = 2280, B = 1313362, arrivals 130/122. -/
theorem cell0_arrivals :
    iter 130 1313362 = 1 ∧ iter 122 11820257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1313362 ↔ P 11820257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 1313362 = iter 129 11820257 := by
  decide +kernel
/-- Cell 1 at j = 1140: u = 1 + 1140*4 = 4561, B = 2627218, arrivals 123/142. -/
theorem cell1_arrivals :
    iter 123 2627218 = 1 ∧ iter 142 23644961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2627218 ↔ P 23644961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2627218 ≠ iter k 23644961 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1140: u = 7 + 1140*8 = 9127, B = 5257234, arrivals 100/100. -/
theorem cell2_arrivals :
    iter 100 5257234 = 1 ∧ iter 100 47315105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5257234 ↔ P 47315105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 72, value 1505. -/
theorem cell2_meet : iter 72 5257234 = iter 72 47315105 := by
  decide +kernel
/-- Cell 3 at j = 1140: u = 11 + 1140*16 = 18251, B = 10512658, arrivals 144/201. -/
theorem cell3_arrivals :
    iter 144 10512658 = 1 ∧ iter 201 94613921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10512658 ↔ P 94613921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10512658 ≠ iter k 94613921 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1140: u = 19 + 1140*32 = 36499, B = 21023506, arrivals 80/164. -/
theorem cell4_arrivals :
    iter 80 21023506 = 1 ∧ iter 164 189211553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21023506 ↔ P 189211553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 163, value 2. -/
theorem cell4_meet : iter 163 21023506 = iter 163 189211553 := by
  decide +kernel
/-- Cell 5 at j = 1140: u = 3 + 1140*64 = 72963, B = 42026770, arrivals 173/165. -/
theorem cell5_arrivals :
    iter 173 42026770 = 1 ∧ iter 165 378240929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42026770 ↔ P 378240929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 2. -/
theorem cell5_meet : iter 172 42026770 = iter 172 378240929 := by
  decide +kernel
/-- Cell 6 at j = 1140: u = 99 + 1140*128 = 146019, B = 84107026, arrivals 147/104. -/
theorem cell6_arrivals :
    iter 147 84107026 = 1 ∧ iter 104 756963233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84107026 ↔ P 756963233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 84107026 ≠ iter k 756963233 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1140: u = 35 + 1140*256 = 291875, B = 168120082, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 168120082 = 1 ∧ iter 129 1513080737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168120082 ↔ P 1513080737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 16830992. -/
theorem cell7_meet : iter 16 168120082 = iter 16 1513080737 := by
  decide +kernel
/-- Cell 8 at j = 1140: u = 419 + 1140*512 = 584099, B = 336441106, arrivals 168/130. -/
theorem cell8_arrivals :
    iter 168 336441106 = 1 ∧ iter 130 3027969953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336441106 ↔ P 3027969953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 167, value 2. -/
theorem cell8_meet : iter 167 336441106 = iter 167 3027969953 := by
  decide +kernel
/-- Cell 9 at j = 1140: u = 675 + 1140*1024 = 1168035, B = 672788242, arrivals 280/280. -/
theorem cell9_arrivals :
    iter 280 672788242 = 1 ∧ iter 280 6055094177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 672788242 ↔ P 6055094177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 58, value 4325339. -/
theorem cell9_meet : iter 58 672788242 = iter 58 6055094177 := by
  decide +kernel
/-- Cell 10 at j = 1140: u = 163 + 1140*2048 = 2334883, B = 1344892690, arrivals 132/124. -/
theorem cell10_arrivals :
    iter 132 1344892690 = 1 ∧ iter 124 12104034209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1344892690 ↔ P 12104034209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 131, value 2. -/
theorem cell10_meet : iter 131 1344892690 = iter 131 12104034209 := by
  decide +kernel
/-- Cell 11 at j = 1140: u = 1187 + 1140*4096 = 4670627, B = 2690281234, arrivals 144/144. -/
theorem cell11_arrivals :
    iter 144 2690281234 = 1 ∧ iter 144 24212531105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2690281234 ↔ P 24212531105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 28406099. -/
theorem cell11_meet : iter 24 2690281234 = iter 24 24212531105 := by
  decide +kernel
/-- Cell 12 at j = 1140: u = 7331 + 1140*8192 = 9346211, B = 5383417618, arrivals 153/172. -/
theorem cell12_arrivals :
    iter 153 5383417618 = 1 ∧ iter 172 48450758561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5383417618 ↔ P 48450758561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5383417618 ≠ iter k 48450758561 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1140: u = 3235 + 1140*16384 = 18680995, B = 10760253202, arrivals 143/143. -/
theorem cell13_arrivals :
    iter 143 10760253202 = 1 ∧ iter 143 96842278817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10760253202 ↔ P 96842278817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 44, value 172747910. -/
theorem cell13_meet : iter 44 10760253202 = iter 44 96842278817 := by
  decide +kernel
/-- Cell 14 at j = 1140: u = 11427 + 1140*32768 = 37366947, B = 21523361554, arrivals 174/174. -/
theorem cell14_arrivals :
    iter 174 21523361554 = 1 ∧ iter 174 193710253985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21523361554 ↔ P 193710253985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 50, value 16197266. -/
theorem cell14_meet : iter 50 21523361554 = iter 50 193710253985 := by
  decide +kernel
/-- Cell 16 at j = 1140: u = 27811 + 1140*131072 = 149449891, B = 86083137298, arrivals 114/114. -/
theorem cell16_arrivals :
    iter 114 86083137298 = 1 ∧ iter 114 774748235681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86083137298 ↔ P 774748235681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 161770592. -/
theorem cell16_meet : iter 36 86083137298 = iter 36 774748235681 := by
  decide +kernel
/-- Cell 17 at j = 1140: u = 224419 + 1140*262144 = 299068579, B = 172263501586, arrivals 158/196. -/
theorem cell17_arrivals :
    iter 158 172263501586 = 1 ∧ iter 196 1550371514273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172263501586 ↔ P 1550371514273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 195, value 2. -/
theorem cell17_meet : iter 195 172263501586 = iter 195 1550371514273 := by
  decide +kernel
/-- Cell 18 at j = 1140: u = 93347 + 1140*524288 = 597781667, B = 344322240274, arrivals 148/224. -/
theorem cell18_arrivals :
    iter 148 344322240274 = 1 ∧ iter 224 3098900162465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344322240274 ↔ P 3098900162465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 223, value 2. -/
theorem cell18_meet : iter 223 344322240274 = iter 223 3098900162465 := by
  decide +kernel
/-- Cell 28 at j = 1140: u = 409824419 + 1140*452984832 = 516812532899, B = 297684018949906, arrivals 194/194. -/
theorem cell28_arrivals :
    iter 194 297684018949906 = 1 ∧ iter 194 2679156170549153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297684018949906 ↔ P 2679156170549153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 37336693511. -/
theorem cell28_meet : iter 51 297684018949906 = iter 51 2679156170549153 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1140: [1, 3, 6, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2627218 ≠ iter k 23644961 ∧
    iter k 10512658 ≠ iter k 94613921 ∧
    iter k 84107026 ≠ iter k 756963233 ∧
    iter k 5383417618 ≠ iter k 48450758561 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1140

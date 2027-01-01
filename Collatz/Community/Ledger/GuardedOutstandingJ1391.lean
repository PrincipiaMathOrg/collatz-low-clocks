set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1391.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1391, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1391 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1391.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1391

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










/-- Cell 0 at j = 1391: u = 0 + 1391*2 = 2782, B = 1602514, arrivals 65/81. -/
theorem cell0_arrivals :
    iter 65 1602514 = 1 ∧ iter 81 14422625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1602514 ↔ P 14422625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 80, value 2. -/
theorem cell0_meet : iter 80 1602514 = iter 80 14422625 := by
  decide +kernel
/-- Cell 1 at j = 1391: u = 1 + 1391*4 = 5565, B = 3205522, arrivals 55/98. -/
theorem cell1_arrivals :
    iter 55 3205522 = 1 ∧ iter 98 28849697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3205522 ↔ P 28849697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3205522 ≠ iter k 28849697 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1391: u = 7 + 1391*8 = 11135, B = 6413842, arrivals 194/156. -/
theorem cell2_arrivals :
    iter 194 6413842 = 1 ∧ iter 156 57724577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6413842 ↔ P 57724577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 193, value 2. -/
theorem cell2_meet : iter 193 6413842 = iter 193 57724577 := by
  decide +kernel
/-- Cell 3 at j = 1391: u = 11 + 1391*16 = 22267, B = 12825874, arrivals 57/57. -/
theorem cell3_arrivals :
    iter 57 12825874 = 1 ∧ iter 57 115432865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12825874 ↔ P 115432865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 36, value 24104. -/
theorem cell3_meet : iter 36 12825874 = iter 36 115432865 := by
  decide +kernel
/-- Cell 4 at j = 1391: u = 19 + 1391*32 = 44531, B = 25649938, arrivals 69/158. -/
theorem cell4_arrivals :
    iter 69 25649938 = 1 ∧ iter 158 230849441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25649938 ↔ P 230849441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 25649938 ≠ iter k 230849441 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1391: u = 3 + 1391*64 = 89027, B = 51279634, arrivals 178/132. -/
theorem cell5_arrivals :
    iter 178 51279634 = 1 ∧ iter 132 461516705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51279634 ↔ P 461516705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 177, value 2. -/
theorem cell5_meet : iter 177 51279634 = iter 177 461516705 := by
  decide +kernel
/-- Cell 6 at j = 1391: u = 99 + 1391*128 = 178147, B = 102612754, arrivals 125/198. -/
theorem cell6_arrivals :
    iter 125 102612754 = 1 ∧ iter 198 923514785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102612754 ↔ P 923514785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 102612754 ≠ iter k 923514785 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1391: u = 35 + 1391*256 = 356131, B = 205131538, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 205131538 = 1 ∧ iter 134 1846183841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205131538 ↔ P 1846183841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 46206713. -/
theorem cell7_meet : iter 18 205131538 = iter 18 1846183841 := by
  decide +kernel
/-- Cell 8 at j = 1391: u = 419 + 1391*512 = 712611, B = 410464018, arrivals 89/105. -/
theorem cell8_arrivals :
    iter 89 410464018 = 1 ∧ iter 105 3694176161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410464018 ↔ P 3694176161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 104, value 2. -/
theorem cell8_meet : iter 104 410464018 = iter 104 3694176161 := by
  decide +kernel
/-- Cell 9 at j = 1391: u = 675 + 1391*1024 = 1425059, B = 820834066, arrivals 90/163. -/
theorem cell9_arrivals :
    iter 90 820834066 = 1 ∧ iter 163 7387506593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 820834066 ↔ P 7387506593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 820834066 ≠ iter k 7387506593 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1391: u = 163 + 1391*2048 = 2848931, B = 1640984338, arrivals 91/159. -/
theorem cell10_arrivals :
    iter 91 1640984338 = 1 ∧ iter 159 14768859041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1640984338 ↔ P 14768859041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 1640984338 = iter 158 14768859041 := by
  decide +kernel
/-- Cell 11 at j = 1391: u = 1187 + 1391*4096 = 5698723, B = 3282464530, arrivals 100/160. -/
theorem cell11_arrivals :
    iter 100 3282464530 = 1 ∧ iter 160 29542180769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3282464530 ↔ P 29542180769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 3282464530 = iter 159 29542180769 := by
  decide +kernel
/-- Cell 12 at j = 1391: u = 7331 + 1391*8192 = 11402403, B = 6567784210, arrivals 166/131. -/
theorem cell12_arrivals :
    iter 166 6567784210 = 1 ∧ iter 131 59110057889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6567784210 ↔ P 59110057889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6567784210 ≠ iter k 59110057889 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1391: u = 3235 + 1391*16384 = 22793379, B = 13128986386, arrivals 194/259. -/
theorem cell13_arrivals :
    iter 194 13128986386 = 1 ∧ iter 259 118160877473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13128986386 ↔ P 118160877473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13128986386 ≠ iter k 118160877473 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1391: u = 11427 + 1391*32768 = 45591715, B = 26260827922, arrivals 103/336. -/
theorem cell14_arrivals :
    iter 103 26260827922 = 1 ∧ iter 336 236347451297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26260827922 ↔ P 236347451297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 26260827922 ≠ iter k 236347451297 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1391: u = 27811 + 1391*131072 = 182348963, B = 105033002770, arrivals 165/165. -/
theorem cell16_arrivals :
    iter 165 105033002770 = 1 ∧ iter 165 945297024929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105033002770 ↔ P 945297024929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 56, value 33345803. -/
theorem cell16_meet : iter 56 105033002770 = iter 56 945297024929 := by
  decide +kernel
/-- Cell 17 at j = 1391: u = 224419 + 1391*262144 = 364866723, B = 210163232530, arrivals 152/152. -/
theorem cell17_arrivals :
    iter 152 210163232530 = 1 ∧ iter 152 1891469092769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210163232530 ↔ P 1891469092769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 65, value 390953. -/
theorem cell17_meet : iter 65 210163232530 = iter 65 1891469092769 := by
  decide +kernel
/-- Cell 18 at j = 1391: u = 93347 + 1391*524288 = 729377955, B = 420121702162, arrivals 153/210. -/
theorem cell18_arrivals :
    iter 153 420121702162 = 1 ∧ iter 210 3781095319457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420121702162 ↔ P 3781095319457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 420121702162 ≠ iter k 3781095319457 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1391: u = 409824419 + 1391*452984832 = 630511725731, B = 363174754021138, arrivals 158/172. -/
theorem cell28_arrivals :
    iter 158 363174754021138 = 1 ∧ iter 172 3268572786190241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363174754021138 ↔ P 3268572786190241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 171, value 2. -/
theorem cell28_meet : iter 171 363174754021138 = iter 171 3268572786190241 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1391: [1, 4, 6, 9, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3205522 ≠ iter k 28849697 ∧
    iter k 25649938 ≠ iter k 230849441 ∧
    iter k 102612754 ≠ iter k 923514785 ∧
    iter k 820834066 ≠ iter k 7387506593 ∧
    iter k 6567784210 ≠ iter k 59110057889 ∧
    iter k 13128986386 ≠ iter k 118160877473 ∧
    iter k 26260827922 ≠ iter k 236347451297 ∧
    iter k 420121702162 ≠ iter k 3781095319457 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1391

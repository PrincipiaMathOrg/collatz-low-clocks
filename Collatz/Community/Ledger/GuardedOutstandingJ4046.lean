set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4046.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4046, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4046 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4046.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4046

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










/-- Cell 0 at j = 4046: u = 0 + 4046*2 = 8092, B = 4661074, arrivals 165/165. -/
theorem cell0_arrivals :
    iter 165 4661074 = 1 ∧ iter 165 41949665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4661074 ↔ P 41949665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 72, value 1334. -/
theorem cell0_meet : iter 72 4661074 = iter 72 41949665 := by
  decide +kernel
/-- Cell 1 at j = 4046: u = 1 + 4046*4 = 16185, B = 9322642, arrivals 174/166. -/
theorem cell1_arrivals :
    iter 174 9322642 = 1 ∧ iter 166 83903777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9322642 ↔ P 83903777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 173, value 2. -/
theorem cell1_meet : iter 173 9322642 = iter 173 83903777 := by
  decide +kernel
/-- Cell 2 at j = 4046: u = 7 + 4046*8 = 32375, B = 18648082, arrivals 91/137. -/
theorem cell2_arrivals :
    iter 91 18648082 = 1 ∧ iter 137 167832737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18648082 ↔ P 167832737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 136, value 2. -/
theorem cell2_meet : iter 136 18648082 = iter 136 167832737 := by
  decide +kernel
/-- Cell 3 at j = 4046: u = 11 + 4046*16 = 64747, B = 37294354, arrivals 106/106. -/
theorem cell3_arrivals :
    iter 106 37294354 = 1 ∧ iter 106 335649185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37294354 ↔ P 335649185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 73, value 16004. -/
theorem cell3_meet : iter 73 37294354 = iter 73 335649185 := by
  decide +kernel
/-- Cell 4 at j = 4046: u = 19 + 4046*32 = 129491, B = 74586898, arrivals 107/169. -/
theorem cell4_arrivals :
    iter 107 74586898 = 1 ∧ iter 169 671282081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74586898 ↔ P 671282081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 74586898 = iter 168 671282081 := by
  decide +kernel
/-- Cell 5 at j = 4046: u = 3 + 4046*64 = 258947, B = 149153554, arrivals 151/151. -/
theorem cell5_arrivals :
    iter 151 149153554 = 1 ∧ iter 151 1342381985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149153554 ↔ P 1342381985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 63, value 269693. -/
theorem cell5_meet : iter 63 149153554 = iter 63 1342381985 := by
  decide +kernel
/-- Cell 6 at j = 4046: u = 99 + 4046*128 = 517987, B = 298360594, arrivals 109/125. -/
theorem cell6_arrivals :
    iter 109 298360594 = 1 ∧ iter 125 2685245345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298360594 ↔ P 2685245345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 124, value 2. -/
theorem cell6_meet : iter 124 298360594 = iter 124 2685245345 := by
  decide +kernel
/-- Cell 7 at j = 4046: u = 35 + 4046*256 = 1035811, B = 596627218, arrivals 96/96. -/
theorem cell7_arrivals :
    iter 96 596627218 = 1 ∧ iter 96 5369644961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596627218 ↔ P 5369644961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 48, value 66521. -/
theorem cell7_meet : iter 48 596627218 = iter 48 5369644961 := by
  decide +kernel
/-- Cell 8 at j = 4046: u = 419 + 4046*512 = 2071971, B = 1193455378, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 1193455378 = 1 ∧ iter 135 10741098401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1193455378 ↔ P 10741098401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 134415335. -/
theorem cell8_meet : iter 19 1193455378 = iter 19 10741098401 := by
  decide +kernel
/-- Cell 9 at j = 4046: u = 675 + 4046*1024 = 4143779, B = 2386816786, arrivals 112/144. -/
theorem cell9_arrivals :
    iter 112 2386816786 = 1 ∧ iter 144 21481351073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2386816786 ↔ P 21481351073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 143, value 2. -/
theorem cell9_meet : iter 143 2386816786 = iter 143 21481351073 := by
  decide +kernel
/-- Cell 10 at j = 4046: u = 163 + 4046*2048 = 8286371, B = 4772949778, arrivals 175/197. -/
theorem cell10_arrivals :
    iter 175 4772949778 = 1 ∧ iter 197 42956548001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4772949778 ↔ P 42956548001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 196, value 2. -/
theorem cell10_meet : iter 196 4772949778 = iter 196 42956548001 := by
  decide +kernel
/-- Cell 11 at j = 4046: u = 1187 + 4046*4096 = 16573603, B = 9546395410, arrivals 241/176. -/
theorem cell11_arrivals :
    iter 241 9546395410 = 1 ∧ iter 176 85917558689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9546395410 ↔ P 85917558689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9546395410 ≠ iter k 85917558689 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4046: u = 7331 + 4046*8192 = 33152163, B = 19095645970, arrivals 101/131. -/
theorem cell12_arrivals :
    iter 101 19095645970 = 1 ∧ iter 131 171860813729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19095645970 ↔ P 171860813729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 130, value 2. -/
theorem cell12_meet : iter 130 19095645970 = iter 130 171860813729 := by
  decide +kernel
/-- Cell 13 at j = 4046: u = 3235 + 4046*16384 = 66292899, B = 38184709906, arrivals 178/224. -/
theorem cell13_arrivals :
    iter 178 38184709906 = 1 ∧ iter 224 343662389153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38184709906 ↔ P 343662389153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 223, value 2. -/
theorem cell13_meet : iter 223 38184709906 = iter 223 343662389153 := by
  decide +kernel
/-- Cell 14 at j = 4046: u = 11427 + 4046*32768 = 132590755, B = 76372274962, arrivals 225/225. -/
theorem cell14_arrivals :
    iter 225 76372274962 = 1 ∧ iter 225 687350474657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76372274962 ↔ P 687350474657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 117, value 19487. -/
theorem cell14_meet : iter 117 76372274962 = iter 117 687350474657 := by
  decide +kernel
/-- Cell 16 at j = 4046: u = 27811 + 4046*131072 = 530345123, B = 305478790930, arrivals 246/181. -/
theorem cell16_arrivals :
    iter 246 305478790930 = 1 ∧ iter 181 2749309118369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305478790930 ↔ P 2749309118369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 305478790930 ≠ iter k 2749309118369 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4046: u = 224419 + 4046*262144 = 1060859043, B = 611054808850, arrivals 190/204. -/
theorem cell17_arrivals :
    iter 190 611054808850 = 1 ∧ iter 204 5499493279649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611054808850 ↔ P 5499493279649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 611054808850 = iter 203 5499493279649 := by
  decide +kernel
/-- Cell 18 at j = 4046: u = 93347 + 4046*524288 = 2121362595, B = 1221904854802, arrivals 126/205. -/
theorem cell18_arrivals :
    iter 126 1221904854802 = 1 ∧ iter 205 10997143693217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1221904854802 ↔ P 10997143693217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1221904854802 ≠ iter k 10997143693217 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4046: u = 409824419 + 4046*452984832 = 1833186454691, B = 1055915397902098, arrivals 188/383. -/
theorem cell28_arrivals :
    iter 188 1055915397902098 = 1 ∧ iter 383 9503238581118881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1055915397902098 ↔ P 9503238581118881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1055915397902098 ≠ iter k 9503238581118881 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 4046: [11, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9546395410 ≠ iter k 85917558689 ∧
    iter k 305478790930 ≠ iter k 2749309118369 ∧
    iter k 1221904854802 ≠ iter k 10997143693217 ∧
    iter k 1055915397902098 ≠ iter k 9503238581118881 :=
  ⟨cell11_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4046

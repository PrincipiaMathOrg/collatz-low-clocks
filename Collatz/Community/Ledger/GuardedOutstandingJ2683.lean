set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2683.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2683, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2683 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2683.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2683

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










/-- Cell 0 at j = 2683: u = 0 + 2683*2 = 5366, B = 3090898, arrivals 39/166. -/
theorem cell0_arrivals :
    iter 39 3090898 = 1 ∧ iter 166 27818081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3090898 ↔ P 27818081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3090898 ≠ iter k 27818081 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2683: u = 1 + 2683*4 = 10733, B = 6182290, arrivals 72/72. -/
theorem cell1_arrivals :
    iter 72 6182290 = 1 ∧ iter 72 55640609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6182290 ↔ P 55640609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 50, value 173. -/
theorem cell1_meet : iter 50 6182290 = iter 50 55640609 := by
  decide +kernel
/-- Cell 2 at j = 2683: u = 7 + 2683*8 = 21471, B = 12367378, arrivals 130/130. -/
theorem cell2_arrivals :
    iter 130 12367378 = 1 ∧ iter 130 111306401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12367378 ↔ P 111306401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 31, value 247907. -/
theorem cell2_meet : iter 31 12367378 = iter 31 111306401 := by
  decide +kernel
/-- Cell 3 at j = 2683: u = 11 + 2683*16 = 42939, B = 24732946, arrivals 142/150. -/
theorem cell3_arrivals :
    iter 142 24732946 = 1 ∧ iter 150 222596513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24732946 ↔ P 222596513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 149, value 2. -/
theorem cell3_meet : iter 149 24732946 = iter 149 222596513 := by
  decide +kernel
/-- Cell 4 at j = 2683: u = 19 + 2683*32 = 85875, B = 49464082, arrivals 124/159. -/
theorem cell4_arrivals :
    iter 124 49464082 = 1 ∧ iter 159 445176737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49464082 ↔ P 445176737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 49464082 ≠ iter k 445176737 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2683: u = 3 + 2683*64 = 171715, B = 98907922, arrivals 141/141. -/
theorem cell5_arrivals :
    iter 141 98907922 = 1 ∧ iter 141 890171297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98907922 ↔ P 890171297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 78, value 35810. -/
theorem cell5_meet : iter 78 98907922 = iter 78 890171297 := by
  decide +kernel
/-- Cell 6 at j = 2683: u = 99 + 2683*128 = 343523, B = 197869330, arrivals 153/218. -/
theorem cell6_arrivals :
    iter 153 197869330 = 1 ∧ iter 218 1780823969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197869330 ↔ P 1780823969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 197869330 ≠ iter k 1780823969 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2683: u = 35 + 2683*256 = 686883, B = 395644690, arrivals 211/211. -/
theorem cell7_arrivals :
    iter 211 395644690 = 1 ∧ iter 211 3560802209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395644690 ↔ P 3560802209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 300781937. -/
theorem cell7_meet : iter 21 395644690 = iter 21 3560802209 := by
  decide +kernel
/-- Cell 8 at j = 2683: u = 419 + 2683*512 = 1374115, B = 791490322, arrivals 128/220. -/
theorem cell8_arrivals :
    iter 128 791490322 = 1 ∧ iter 220 7123412897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 791490322 ↔ P 7123412897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 219, value 2. -/
theorem cell8_meet : iter 219 791490322 = iter 219 7123412897 := by
  decide +kernel
/-- Cell 9 at j = 2683: u = 675 + 2683*1024 = 2748067, B = 1582886674, arrivals 129/129. -/
theorem cell9_arrivals :
    iter 129 1582886674 = 1 ∧ iter 129 14245980065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1582886674 ↔ P 14245980065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 54, value 74450. -/
theorem cell9_meet : iter 54 1582886674 = iter 54 14245980065 := by
  decide +kernel
/-- Cell 10 at j = 2683: u = 163 + 2683*2048 = 5494947, B = 3165089554, arrivals 84/103. -/
theorem cell10_arrivals :
    iter 84 3165089554 = 1 ∧ iter 103 28485805985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3165089554 ↔ P 28485805985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3165089554 ≠ iter k 28485805985 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2683: u = 1187 + 2683*4096 = 10990755, B = 6330674962, arrivals 177/104. -/
theorem cell11_arrivals :
    iter 177 6330674962 = 1 ∧ iter 104 56976074657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6330674962 ↔ P 56976074657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6330674962 ≠ iter k 56976074657 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2683: u = 7331 + 2683*8192 = 21986467, B = 12664205074, arrivals 186/224. -/
theorem cell12_arrivals :
    iter 186 12664205074 = 1 ∧ iter 224 113977845665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12664205074 ↔ P 113977845665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 223, value 2. -/
theorem cell12_meet : iter 223 12664205074 = iter 223 113977845665 := by
  decide +kernel
/-- Cell 13 at j = 2683: u = 3235 + 2683*16384 = 43961507, B = 25321828114, arrivals 168/152. -/
theorem cell13_arrivals :
    iter 168 25321828114 = 1 ∧ iter 152 227896453025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25321828114 ↔ P 227896453025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 167, value 2. -/
theorem cell13_meet : iter 167 25321828114 = iter 167 227896453025 := by
  decide +kernel
/-- Cell 14 at j = 2683: u = 11427 + 2683*32768 = 87927971, B = 50646511378, arrivals 123/180. -/
theorem cell14_arrivals :
    iter 123 50646511378 = 1 ∧ iter 180 455818602401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50646511378 ↔ P 455818602401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 50646511378 ≠ iter k 455818602401 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2683: u = 27811 + 2683*131072 = 351693987, B = 202575736594, arrivals 106/106. -/
theorem cell16_arrivals :
    iter 106 202575736594 = 1 ∧ iter 106 1823181629345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202575736594 ↔ P 1823181629345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 401053772. -/
theorem cell16_meet : iter 28 202575736594 = iter 28 1823181629345 := by
  decide +kernel
/-- Cell 17 at j = 2683: u = 224419 + 2683*262144 = 703556771, B = 405248700178, arrivals 229/183. -/
theorem cell17_arrivals :
    iter 229 405248700178 = 1 ∧ iter 183 3647238301601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405248700178 ↔ P 3647238301601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 228, value 2. -/
theorem cell17_meet : iter 228 405248700178 = iter 228 3647238301601 := by
  decide +kernel
/-- Cell 18 at j = 2683: u = 93347 + 2683*524288 = 1406758051, B = 810292637458, arrivals 127/154. -/
theorem cell18_arrivals :
    iter 127 810292637458 = 1 ∧ iter 154 7292633737121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 810292637458 ↔ P 7292633737121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 810292637458 ≠ iter k 7292633737121 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2683: u = 409824419 + 2683*452984832 = 1215768128675, B = 700282442116882, arrivals 281/197. -/
theorem cell28_arrivals :
    iter 281 700282442116882 = 1 ∧ iter 197 6302541979051937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 700282442116882 ↔ P 6302541979051937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 280, value 2. -/
theorem cell28_meet : iter 280 700282442116882 = iter 280 6302541979051937 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2683: [0, 4, 6, 10, 11, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3090898 ≠ iter k 27818081 ∧
    iter k 49464082 ≠ iter k 445176737 ∧
    iter k 197869330 ≠ iter k 1780823969 ∧
    iter k 3165089554 ≠ iter k 28485805985 ∧
    iter k 6330674962 ≠ iter k 56976074657 ∧
    iter k 50646511378 ≠ iter k 455818602401 ∧
    iter k 810292637458 ≠ iter k 7292633737121 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2683

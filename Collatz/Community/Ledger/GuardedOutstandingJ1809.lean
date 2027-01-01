set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1809.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1809, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1809 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1809.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1809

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










/-- Cell 0 at j = 1809: u = 0 + 1809*2 = 3618, B = 2084050, arrivals 91/148. -/
theorem cell0_arrivals :
    iter 91 2084050 = 1 ∧ iter 148 18756449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2084050 ↔ P 18756449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2084050 ≠ iter k 18756449 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1809: u = 1 + 1809*4 = 7237, B = 4168594, arrivals 54/92. -/
theorem cell1_arrivals :
    iter 54 4168594 = 1 ∧ iter 92 37517345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4168594 ↔ P 37517345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 91, value 2. -/
theorem cell1_meet : iter 91 4168594 = iter 91 37517345 := by
  decide +kernel
/-- Cell 2 at j = 1809: u = 7 + 1809*8 = 14479, B = 8339986, arrivals 77/77. -/
theorem cell2_arrivals :
    iter 77 8339986 = 1 ∧ iter 77 75059873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8339986 ↔ P 75059873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 25, value 396272. -/
theorem cell2_meet : iter 25 8339986 = iter 25 75059873 := by
  decide +kernel
/-- Cell 3 at j = 1809: u = 11 + 1809*16 = 28955, B = 16678162, arrivals 78/124. -/
theorem cell3_arrivals :
    iter 78 16678162 = 1 ∧ iter 124 150103457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16678162 ↔ P 150103457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 123, value 2. -/
theorem cell3_meet : iter 123 16678162 = iter 123 150103457 := by
  decide +kernel
/-- Cell 4 at j = 1809: u = 19 + 1809*32 = 57907, B = 33354514, arrivals 79/79. -/
theorem cell4_arrivals :
    iter 79 33354514 = 1 ∧ iter 79 300190625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33354514 ↔ P 300190625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 33, value 167150. -/
theorem cell4_meet : iter 33 33354514 = iter 33 300190625 := by
  decide +kernel
/-- Cell 5 at j = 1809: u = 3 + 1809*64 = 115779, B = 66688786, arrivals 96/96. -/
theorem cell5_arrivals :
    iter 96 66688786 = 1 ∧ iter 96 600199073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66688786 ↔ P 600199073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 56, value 7058. -/
theorem cell5_meet : iter 56 66688786 = iter 56 600199073 := by
  decide +kernel
/-- Cell 6 at j = 1809: u = 99 + 1809*128 = 231651, B = 133431058, arrivals 200/143. -/
theorem cell6_arrivals :
    iter 200 133431058 = 1 ∧ iter 143 1200879521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133431058 ↔ P 1200879521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 133431058 ≠ iter k 1200879521 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1809: u = 35 + 1809*256 = 463139, B = 266768146, arrivals 128/128. -/
theorem cell7_arrivals :
    iter 128 266768146 = 1 ∧ iter 128 2400913313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266768146 ↔ P 2400913313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 40060406. -/
theorem cell7_meet : iter 17 266768146 = iter 17 2400913313 := by
  decide +kernel
/-- Cell 8 at j = 1809: u = 419 + 1809*512 = 926627, B = 533737234, arrivals 137/137. -/
theorem cell8_arrivals :
    iter 137 533737234 = 1 ∧ iter 137 4803635105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533737234 ↔ P 4803635105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 51, value 66944. -/
theorem cell8_meet : iter 51 533737234 = iter 51 4803635105 := by
  decide +kernel
/-- Cell 9 at j = 1809: u = 675 + 1809*1024 = 1853091, B = 1067380498, arrivals 157/157. -/
theorem cell9_arrivals :
    iter 157 1067380498 = 1 ∧ iter 157 9606424481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1067380498 ↔ P 9606424481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 3008792. -/
theorem cell9_meet : iter 37 1067380498 = iter 37 9606424481 := by
  decide +kernel
/-- Cell 10 at j = 1809: u = 163 + 1809*2048 = 3704995, B = 2134077202, arrivals 85/147. -/
theorem cell10_arrivals :
    iter 85 2134077202 = 1 ∧ iter 147 19206694817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2134077202 ↔ P 19206694817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 146, value 2. -/
theorem cell10_meet : iter 146 2134077202 = iter 146 19206694817 := by
  decide +kernel
/-- Cell 11 at j = 1809: u = 1187 + 1809*4096 = 7410851, B = 4268650258, arrivals 116/159. -/
theorem cell11_arrivals :
    iter 116 4268650258 = 1 ∧ iter 159 38417852321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4268650258 ↔ P 38417852321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4268650258 ≠ iter k 38417852321 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1809: u = 7331 + 1809*8192 = 14826659, B = 8540155666, arrivals 225/84. -/
theorem cell12_arrivals :
    iter 225 8540155666 = 1 ∧ iter 84 76861400993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8540155666 ↔ P 76861400993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8540155666 ≠ iter k 76861400993 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1809: u = 3235 + 1809*16384 = 29641891, B = 17073729298, arrivals 134/218. -/
theorem cell13_arrivals :
    iter 134 17073729298 = 1 ∧ iter 218 153663563681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17073729298 ↔ P 153663563681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 217, value 2. -/
theorem cell13_meet : iter 217 17073729298 = iter 217 153663563681 := by
  decide +kernel
/-- Cell 14 at j = 1809: u = 11427 + 1809*32768 = 59288739, B = 34150313746, arrivals 189/151. -/
theorem cell14_arrivals :
    iter 189 34150313746 = 1 ∧ iter 151 307352823713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34150313746 ↔ P 307352823713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 188, value 2. -/
theorem cell14_meet : iter 188 34150313746 = iter 188 307352823713 := by
  decide +kernel
/-- Cell 16 at j = 1809: u = 27811 + 1809*131072 = 237137059, B = 136590946066, arrivals 210/164. -/
theorem cell16_arrivals :
    iter 210 136590946066 = 1 ∧ iter 164 1229318514593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136590946066 ↔ P 1229318514593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 209, value 2. -/
theorem cell16_meet : iter 209 136590946066 = iter 209 1229318514593 := by
  decide +kernel
/-- Cell 17 at j = 1809: u = 224419 + 1809*262144 = 474442915, B = 273279119122, arrivals 146/146. -/
theorem cell17_arrivals :
    iter 146 273279119122 = 1 ∧ iter 146 2459512072097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273279119122 ↔ P 2459512072097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 46, value 13541033. -/
theorem cell17_meet : iter 46 273279119122 = iter 46 2459512072097 := by
  decide +kernel
/-- Cell 18 at j = 1809: u = 93347 + 1809*524288 = 948530339, B = 546353475346, arrivals 166/223. -/
theorem cell18_arrivals :
    iter 166 546353475346 = 1 ∧ iter 223 4917181278113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546353475346 ↔ P 4917181278113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 546353475346 ≠ iter k 4917181278113 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1809: u = 409824419 + 1809*452984832 = 819859385507, B = 472239006052114, arrivals 228/236. -/
theorem cell28_arrivals :
    iter 228 472239006052114 = 1 ∧ iter 236 4250151054469025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472239006052114 ↔ P 4250151054469025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 235, value 2. -/
theorem cell28_meet : iter 235 472239006052114 = iter 235 4250151054469025 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1809: [0, 6, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2084050 ≠ iter k 18756449 ∧
    iter k 133431058 ≠ iter k 1200879521 ∧
    iter k 4268650258 ≠ iter k 38417852321 ∧
    iter k 8540155666 ≠ iter k 76861400993 ∧
    iter k 546353475346 ≠ iter k 4917181278113 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1809

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1413.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1413, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1413 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1413.  For the 13 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1413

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










/-- Cell 0 at j = 1413: u = 0 + 1413*2 = 2826, B = 1627858, arrivals 173/135. -/
theorem cell0_arrivals :
    iter 173 1627858 = 1 ∧ iter 135 14650721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1627858 ↔ P 14650721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 172, value 2. -/
theorem cell0_meet : iter 172 1627858 = iter 172 14650721 := by
  decide +kernel
/-- Cell 1 at j = 1413: u = 1 + 1413*4 = 5653, B = 3256210, arrivals 82/82. -/
theorem cell1_arrivals :
    iter 82 3256210 = 1 ∧ iter 82 29305889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3256210 ↔ P 29305889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 27, value 116039. -/
theorem cell1_meet : iter 27 3256210 = iter 27 29305889 := by
  decide +kernel
/-- Cell 2 at j = 1413: u = 7 + 1413*8 = 11311, B = 6515218, arrivals 72/221. -/
theorem cell2_arrivals :
    iter 72 6515218 = 1 ∧ iter 221 58636961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6515218 ↔ P 58636961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6515218 ≠ iter k 58636961 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1413: u = 11 + 1413*16 = 22619, B = 13028626, arrivals 81/138. -/
theorem cell3_arrivals :
    iter 81 13028626 = 1 ∧ iter 138 117257633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13028626 ↔ P 117257633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13028626 ≠ iter k 117257633 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1413: u = 19 + 1413*32 = 45235, B = 26055442, arrivals 120/147. -/
theorem cell4_arrivals :
    iter 120 26055442 = 1 ∧ iter 147 234498977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26055442 ↔ P 234498977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 26055442 ≠ iter k 234498977 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1413: u = 3 + 1413*64 = 90435, B = 52090642, arrivals 121/121. -/
theorem cell5_arrivals :
    iter 121 52090642 = 1 ∧ iter 121 468815777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52090642 ↔ P 468815777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 2643050. -/
theorem cell5_meet : iter 36 52090642 = iter 36 468815777 := by
  decide +kernel
/-- Cell 6 at j = 1413: u = 99 + 1413*128 = 180963, B = 104234770, arrivals 149/122. -/
theorem cell6_arrivals :
    iter 149 104234770 = 1 ∧ iter 122 938112929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104234770 ↔ P 938112929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 104234770 ≠ iter k 938112929 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1413: u = 35 + 1413*256 = 361763, B = 208375570, arrivals 123/88. -/
theorem cell7_arrivals :
    iter 123 208375570 = 1 ∧ iter 88 1875380129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208375570 ↔ P 1875380129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 208375570 ≠ iter k 1875380129 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1413: u = 419 + 1413*512 = 723875, B = 416952082, arrivals 181/124. -/
theorem cell8_arrivals :
    iter 181 416952082 = 1 ∧ iter 124 3752568737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416952082 ↔ P 3752568737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 416952082 ≠ iter k 3752568737 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1413: u = 675 + 1413*1024 = 1447587, B = 833810194, arrivals 87/228. -/
theorem cell9_arrivals :
    iter 87 833810194 = 1 ∧ iter 228 7504291745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 833810194 ↔ P 7504291745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 833810194 ≠ iter k 7504291745 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1413: u = 163 + 1413*2048 = 2893987, B = 1666936594, arrivals 183/156. -/
theorem cell10_arrivals :
    iter 183 1666936594 = 1 ∧ iter 156 15002429345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1666936594 ↔ P 15002429345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1666936594 ≠ iter k 15002429345 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1413: u = 1187 + 1413*4096 = 5788835, B = 3334369042, arrivals 314/268. -/
theorem cell11_arrivals :
    iter 314 3334369042 = 1 ∧ iter 268 30009321377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3334369042 ↔ P 30009321377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 313, value 2. -/
theorem cell11_meet : iter 313 3334369042 = iter 313 30009321377 := by
  decide +kernel
/-- Cell 12 at j = 1413: u = 7331 + 1413*8192 = 11582627, B = 6671593234, arrivals 128/185. -/
theorem cell12_arrivals :
    iter 128 6671593234 = 1 ∧ iter 185 60044339105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6671593234 ↔ P 60044339105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6671593234 ≠ iter k 60044339105 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1413: u = 3235 + 1413*16384 = 23153827, B = 13336604434, arrivals 156/156. -/
theorem cell13_arrivals :
    iter 156 13336604434 = 1 ∧ iter 156 120029439905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13336604434 ↔ P 120029439905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 105, value 2126. -/
theorem cell13_meet : iter 105 13336604434 = iter 105 120029439905 := by
  decide +kernel
/-- Cell 14 at j = 1413: u = 11427 + 1413*32768 = 46312611, B = 26676064018, arrivals 187/130. -/
theorem cell14_arrivals :
    iter 187 26676064018 = 1 ∧ iter 130 240084576161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26676064018 ↔ P 240084576161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 26676064018 ≠ iter k 240084576161 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1413: u = 27811 + 1413*131072 = 185232547, B = 106693947154, arrivals 162/159. -/
theorem cell16_arrivals :
    iter 162 106693947154 = 1 ∧ iter 159 960245524385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106693947154 ↔ P 960245524385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 106693947154 ≠ iter k 960245524385 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1413: u = 224419 + 1413*262144 = 370633891, B = 213485121298, arrivals 133/274. -/
theorem cell17_arrivals :
    iter 133 213485121298 = 1 ∧ iter 274 1921366091681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213485121298 ↔ P 1921366091681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 213485121298 ≠ iter k 1921366091681 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1413: u = 93347 + 1413*524288 = 740912291, B = 426765479698, arrivals 161/164. -/
theorem cell18_arrivals :
    iter 161 426765479698 = 1 ∧ iter 164 3840889317281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426765479698 ↔ P 3840889317281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 426765479698 ≠ iter k 3840889317281 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1413: u = 409824419 + 1413*452984832 = 640477392035, B = 368914977812242, arrivals 196/196. -/
theorem cell28_arrivals :
    iter 196 368914977812242 = 1 ∧ iter 196 3320234800310177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368914977812242 ↔ P 3320234800310177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 53, value 1285298858. -/
theorem cell28_meet : iter 53 368914977812242 = iter 53 3320234800310177 := by
  decide +kernel
/-- The 13 opposite-parity cells at j = 1413: [2, 3, 4, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6515218 ≠ iter k 58636961 ∧
    iter k 13028626 ≠ iter k 117257633 ∧
    iter k 26055442 ≠ iter k 234498977 ∧
    iter k 104234770 ≠ iter k 938112929 ∧
    iter k 208375570 ≠ iter k 1875380129 ∧
    iter k 416952082 ≠ iter k 3752568737 ∧
    iter k 833810194 ≠ iter k 7504291745 ∧
    iter k 1666936594 ≠ iter k 15002429345 ∧
    iter k 6671593234 ≠ iter k 60044339105 ∧
    iter k 26676064018 ≠ iter k 240084576161 ∧
    iter k 106693947154 ≠ iter k 960245524385 ∧
    iter k 213485121298 ≠ iter k 1921366091681 ∧
    iter k 426765479698 ≠ iter k 3840889317281 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1413

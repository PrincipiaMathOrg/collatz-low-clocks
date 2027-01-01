set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2269.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2269, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2269 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2269.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2269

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










/-- Cell 0 at j = 2269: u = 0 + 2269*2 = 4538, B = 2613970, arrivals 66/115. -/
theorem cell0_arrivals :
    iter 66 2613970 = 1 ∧ iter 115 23525729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2613970 ↔ P 23525729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2613970 ≠ iter k 23525729 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2269: u = 1 + 2269*4 = 9077, B = 5228434, arrivals 86/208. -/
theorem cell1_arrivals :
    iter 86 5228434 = 1 ∧ iter 208 47055905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5228434 ↔ P 47055905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 207, value 2. -/
theorem cell1_meet : iter 207 5228434 = iter 207 47055905 := by
  decide +kernel
/-- Cell 2 at j = 2269: u = 7 + 2269*8 = 18159, B = 10459666, arrivals 71/133. -/
theorem cell2_arrivals :
    iter 71 10459666 = 1 ∧ iter 133 94136993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10459666 ↔ P 94136993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 132, value 2. -/
theorem cell2_meet : iter 132 10459666 = iter 132 94136993 := by
  decide +kernel
/-- Cell 3 at j = 2269: u = 11 + 2269*16 = 36315, B = 20917522, arrivals 69/88. -/
theorem cell3_arrivals :
    iter 69 20917522 = 1 ∧ iter 88 188257697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20917522 ↔ P 188257697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20917522 ≠ iter k 188257697 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2269: u = 19 + 2269*32 = 72627, B = 41833234, arrivals 173/165. -/
theorem cell4_arrivals :
    iter 173 41833234 = 1 ∧ iter 165 376499105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41833234 ↔ P 376499105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 172, value 2. -/
theorem cell4_meet : iter 172 41833234 = iter 172 376499105 := by
  decide +kernel
/-- Cell 5 at j = 2269: u = 3 + 2269*64 = 145219, B = 83646226, arrivals 174/139. -/
theorem cell5_arrivals :
    iter 174 83646226 = 1 ∧ iter 139 752816033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83646226 ↔ P 752816033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 83646226 ≠ iter k 752816033 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2269: u = 99 + 2269*128 = 290531, B = 167345938, arrivals 110/175. -/
theorem cell6_arrivals :
    iter 110 167345938 = 1 ∧ iter 175 1506113441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167345938 ↔ P 1506113441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 167345938 ≠ iter k 1506113441 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2269: u = 35 + 2269*256 = 580899, B = 334597906, arrivals 76/114. -/
theorem cell7_arrivals :
    iter 76 334597906 = 1 ∧ iter 114 3011381153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334597906 ↔ P 3011381153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 113, value 2. -/
theorem cell7_meet : iter 113 334597906 = iter 113 3011381153 := by
  decide +kernel
/-- Cell 8 at j = 2269: u = 419 + 2269*512 = 1162147, B = 669396754, arrivals 112/215. -/
theorem cell8_arrivals :
    iter 112 669396754 = 1 ∧ iter 215 6024570785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 669396754 ↔ P 6024570785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 669396754 ≠ iter k 6024570785 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2269: u = 675 + 2269*1024 = 2324131, B = 1338699538, arrivals 116/189. -/
theorem cell9_arrivals :
    iter 116 1338699538 = 1 ∧ iter 189 12048295841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1338699538 ↔ P 12048295841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1338699538 ≠ iter k 12048295841 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2269: u = 163 + 2269*2048 = 4647075, B = 2676715282, arrivals 114/144. -/
theorem cell10_arrivals :
    iter 114 2676715282 = 1 ∧ iter 144 24090437537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2676715282 ↔ P 24090437537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 143, value 2. -/
theorem cell10_meet : iter 143 2676715282 = iter 143 24090437537 := by
  decide +kernel
/-- Cell 11 at j = 2269: u = 1187 + 2269*4096 = 9295011, B = 5353926418, arrivals 199/191. -/
theorem cell11_arrivals :
    iter 199 5353926418 = 1 ∧ iter 191 48185337761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5353926418 ↔ P 48185337761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 198, value 2. -/
theorem cell11_meet : iter 198 5353926418 = iter 198 48185337761 := by
  decide +kernel
/-- Cell 12 at j = 2269: u = 7331 + 2269*8192 = 18594979, B = 10710707986, arrivals 143/143. -/
theorem cell12_arrivals :
    iter 143 10710707986 = 1 ∧ iter 143 96396371873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10710707986 ↔ P 96396371873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 90, value 25562. -/
theorem cell12_meet : iter 90 10710707986 = iter 90 96396371873 := by
  decide +kernel
/-- Cell 13 at j = 2269: u = 3235 + 2269*16384 = 37178531, B = 21414833938, arrivals 117/128. -/
theorem cell13_arrivals :
    iter 117 21414833938 = 1 ∧ iter 128 192733505441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21414833938 ↔ P 192733505441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21414833938 ≠ iter k 192733505441 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2269: u = 11427 + 2269*32768 = 74362019, B = 42832523026, arrivals 221/148. -/
theorem cell14_arrivals :
    iter 221 42832523026 = 1 ∧ iter 148 385492707233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42832523026 ↔ P 385492707233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 42832523026 ≠ iter k 385492707233 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2269: u = 27811 + 2269*131072 = 297430179, B = 171319783186, arrivals 120/147. -/
theorem cell16_arrivals :
    iter 120 171319783186 = 1 ∧ iter 147 1541878048673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171319783186 ↔ P 1541878048673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 171319783186 ≠ iter k 1541878048673 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2269: u = 224419 + 2269*262144 = 595029155, B = 342736793362, arrivals 121/186. -/
theorem cell17_arrivals :
    iter 121 342736793362 = 1 ∧ iter 186 3084631140257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342736793362 ↔ P 3084631140257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 342736793362 ≠ iter k 3084631140257 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2269: u = 93347 + 2269*524288 = 1189702819, B = 685268823826, arrivals 122/198. -/
theorem cell18_arrivals :
    iter 122 685268823826 = 1 ∧ iter 198 6167419414433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 685268823826 ↔ P 6167419414433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 197, value 2. -/
theorem cell18_meet : iter 197 685268823826 = iter 197 6167419414433 := by
  decide +kernel
/-- Cell 28 at j = 2269: u = 409824419 + 2269*452984832 = 1028232408227, B = 592261867138834, arrivals 192/192. -/
theorem cell28_arrivals :
    iter 192 592261867138834 = 1 ∧ iter 192 5330356804249505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592261867138834 ↔ P 5330356804249505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 4891114334. -/
theorem cell28_meet : iter 47 592261867138834 = iter 47 5330356804249505 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 2269: [0, 3, 5, 6, 8, 9, 13, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2613970 ≠ iter k 23525729 ∧
    iter k 20917522 ≠ iter k 188257697 ∧
    iter k 83646226 ≠ iter k 752816033 ∧
    iter k 167345938 ≠ iter k 1506113441 ∧
    iter k 669396754 ≠ iter k 6024570785 ∧
    iter k 1338699538 ≠ iter k 12048295841 ∧
    iter k 21414833938 ≠ iter k 192733505441 ∧
    iter k 42832523026 ≠ iter k 385492707233 ∧
    iter k 171319783186 ≠ iter k 1541878048673 ∧
    iter k 342736793362 ≠ iter k 3084631140257 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2269

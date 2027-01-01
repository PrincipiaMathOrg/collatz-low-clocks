set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3132.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3132, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3132 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3132.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3132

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










/-- Cell 0 at j = 3132: u = 0 + 3132*2 = 6264, B = 3608146, arrivals 114/144. -/
theorem cell0_arrivals :
    iter 114 3608146 = 1 ∧ iter 144 32473313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3608146 ↔ P 32473313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 143, value 2. -/
theorem cell0_meet : iter 143 3608146 = iter 143 32473313 := by
  decide +kernel
/-- Cell 1 at j = 3132: u = 1 + 3132*4 = 12529, B = 7216786, arrivals 96/153. -/
theorem cell1_arrivals :
    iter 96 7216786 = 1 ∧ iter 153 64951073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7216786 ↔ P 64951073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7216786 ≠ iter k 64951073 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3132: u = 7 + 3132*8 = 25063, B = 14436370, arrivals 162/154. -/
theorem cell2_arrivals :
    iter 162 14436370 = 1 ∧ iter 154 129927329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14436370 ↔ P 129927329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 161, value 2. -/
theorem cell2_meet : iter 161 14436370 = iter 161 129927329 := by
  decide +kernel
/-- Cell 3 at j = 3132: u = 11 + 3132*16 = 50123, B = 28870930, arrivals 136/174. -/
theorem cell3_arrivals :
    iter 136 28870930 = 1 ∧ iter 174 259838369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28870930 ↔ P 259838369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 173, value 2. -/
theorem cell3_meet : iter 173 28870930 = iter 173 259838369 := by
  decide +kernel
/-- Cell 4 at j = 3132: u = 19 + 3132*32 = 100243, B = 57740050, arrivals 194/99. -/
theorem cell4_arrivals :
    iter 194 57740050 = 1 ∧ iter 99 519660449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57740050 ↔ P 519660449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57740050 ≠ iter k 519660449 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3132: u = 3 + 3132*64 = 200451, B = 115459858, arrivals 119/184. -/
theorem cell5_arrivals :
    iter 119 115459858 = 1 ∧ iter 184 1039138721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115459858 ↔ P 1039138721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 115459858 ≠ iter k 1039138721 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3132: u = 99 + 3132*128 = 400995, B = 230973202, arrivals 104/104. -/
theorem cell6_arrivals :
    iter 104 230973202 = 1 ∧ iter 104 2078758817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230973202 ↔ P 2078758817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 14632778. -/
theorem cell6_meet : iter 23 230973202 = iter 23 2078758817 := by
  decide +kernel
/-- Cell 7 at j = 3132: u = 35 + 3132*256 = 801827, B = 461852434, arrivals 197/197. -/
theorem cell7_arrivals :
    iter 197 461852434 = 1 ∧ iter 197 4156671905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461852434 ↔ P 4156671905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 46237394. -/
theorem cell7_meet : iter 16 461852434 = iter 16 4156671905 := by
  decide +kernel
/-- Cell 8 at j = 3132: u = 419 + 3132*512 = 1604003, B = 923905810, arrivals 106/106. -/
theorem cell8_arrivals :
    iter 106 923905810 = 1 ∧ iter 106 8315152289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 923905810 ↔ P 8315152289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 65, value 139214. -/
theorem cell8_meet : iter 65 923905810 = iter 65 8315152289 := by
  decide +kernel
/-- Cell 9 at j = 3132: u = 675 + 3132*1024 = 3207843, B = 1847717650, arrivals 104/123. -/
theorem cell9_arrivals :
    iter 104 1847717650 = 1 ∧ iter 123 16629458849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1847717650 ↔ P 16629458849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1847717650 ≠ iter k 16629458849 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3132: u = 163 + 3132*2048 = 6414499, B = 3694751506, arrivals 124/200. -/
theorem cell10_arrivals :
    iter 124 3694751506 = 1 ∧ iter 200 33252763553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3694751506 ↔ P 33252763553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 199, value 2. -/
theorem cell10_meet : iter 199 3694751506 = iter 199 33252763553 := by
  decide +kernel
/-- Cell 11 at j = 3132: u = 1187 + 3132*4096 = 12829859, B = 7389998866, arrivals 106/106. -/
theorem cell11_arrivals :
    iter 106 7389998866 = 1 ∧ iter 106 66509989793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7389998866 ↔ P 66509989793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 58522052. -/
theorem cell11_meet : iter 26 7389998866 = iter 26 66509989793 := by
  decide +kernel
/-- Cell 12 at j = 3132: u = 7331 + 3132*8192 = 25664675, B = 14782852882, arrivals 164/159. -/
theorem cell12_arrivals :
    iter 164 14782852882 = 1 ∧ iter 159 133045675937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14782852882 ↔ P 133045675937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14782852882 ≠ iter k 133045675937 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3132: u = 3235 + 3132*16384 = 51317923, B = 29559123730, arrivals 165/203. -/
theorem cell13_arrivals :
    iter 165 29559123730 = 1 ∧ iter 203 266032113569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29559123730 ↔ P 266032113569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 202, value 2. -/
theorem cell13_meet : iter 202 29559123730 = iter 202 266032113569 := by
  decide +kernel
/-- Cell 14 at j = 3132: u = 11427 + 3132*32768 = 102640803, B = 59121102610, arrivals 161/161. -/
theorem cell14_arrivals :
    iter 161 59121102610 = 1 ∧ iter 161 532089923489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59121102610 ↔ P 532089923489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 41, value 281228321. -/
theorem cell14_meet : iter 41 59121102610 = iter 41 532089923489 := by
  decide +kernel
/-- Cell 16 at j = 3132: u = 27811 + 3132*131072 = 410545315, B = 236474101522, arrivals 271/95. -/
theorem cell16_arrivals :
    iter 271 236474101522 = 1 ∧ iter 95 2128266913697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236474101522 ↔ P 2128266913697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 270, value 2. -/
theorem cell16_meet : iter 270 236474101522 = iter 270 2128266913697 := by
  decide +kernel
/-- Cell 17 at j = 3132: u = 224419 + 3132*262144 = 821259427, B = 473045430034, arrivals 234/188. -/
theorem cell17_arrivals :
    iter 234 473045430034 = 1 ∧ iter 188 4257408870305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473045430034 ↔ P 4257408870305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 233, value 2. -/
theorem cell17_meet : iter 233 473045430034 = iter 233 4257408870305 := by
  decide +kernel
/-- Cell 18 at j = 3132: u = 93347 + 3132*524288 = 1642163363, B = 945886097170, arrivals 181/181. -/
theorem cell18_arrivals :
    iter 181 945886097170 = 1 ∧ iter 181 8512974874529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 945886097170 ↔ P 8512974874529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 131, value 10739. -/
theorem cell18_meet : iter 131 945886097170 = iter 131 8512974874529 := by
  decide +kernel
/-- Cell 28 at j = 3132: u = 409824419 + 3132*452984832 = 1419158318243, B = 817435191308050, arrivals 240/202. -/
theorem cell28_arrivals :
    iter 240 817435191308050 = 1 ∧ iter 202 7356916721772449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 817435191308050 ↔ P 7356916721772449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 239, value 2. -/
theorem cell28_meet : iter 239 817435191308050 = iter 239 7356916721772449 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3132: [1, 4, 5, 9, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7216786 ≠ iter k 64951073 ∧
    iter k 57740050 ≠ iter k 519660449 ∧
    iter k 115459858 ≠ iter k 1039138721 ∧
    iter k 1847717650 ≠ iter k 16629458849 ∧
    iter k 14782852882 ≠ iter k 133045675937 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3132

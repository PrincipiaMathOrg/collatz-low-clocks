set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3223.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3223, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3223 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3223.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3223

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










/-- Cell 0 at j = 3223: u = 0 + 3223*2 = 6446, B = 3712978, arrivals 152/122. -/
theorem cell0_arrivals :
    iter 152 3712978 = 1 ∧ iter 122 33416801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3712978 ↔ P 33416801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 151, value 2. -/
theorem cell0_meet : iter 151 3712978 = iter 151 33416801 := by
  decide +kernel
/-- Cell 1 at j = 3223: u = 1 + 3223*4 = 12893, B = 7426450, arrivals 115/123. -/
theorem cell1_arrivals :
    iter 115 7426450 = 1 ∧ iter 123 66838049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7426450 ↔ P 66838049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 122, value 2. -/
theorem cell1_meet : iter 122 7426450 = iter 122 66838049 := by
  decide +kernel
/-- Cell 2 at j = 3223: u = 7 + 3223*8 = 25791, B = 14855698, arrivals 81/97. -/
theorem cell2_arrivals :
    iter 81 14855698 = 1 ∧ iter 97 133701281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14855698 ↔ P 133701281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 96, value 2. -/
theorem cell2_meet : iter 96 14855698 = iter 96 133701281 := by
  decide +kernel
/-- Cell 3 at j = 3223: u = 11 + 3223*16 = 51579, B = 29709586, arrivals 98/136. -/
theorem cell3_arrivals :
    iter 98 29709586 = 1 ∧ iter 136 267386273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29709586 ↔ P 267386273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 2. -/
theorem cell3_meet : iter 135 29709586 = iter 135 267386273 := by
  decide +kernel
/-- Cell 4 at j = 3223: u = 19 + 3223*32 = 103155, B = 59417362, arrivals 99/145. -/
theorem cell4_arrivals :
    iter 99 59417362 = 1 ∧ iter 145 534756257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59417362 ↔ P 534756257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 59417362 = iter 144 534756257 := by
  decide +kernel
/-- Cell 5 at j = 3223: u = 3 + 3223*64 = 206275, B = 118814482, arrivals 84/127. -/
theorem cell5_arrivals :
    iter 84 118814482 = 1 ∧ iter 127 1069330337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118814482 ↔ P 1069330337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 118814482 ≠ iter k 1069330337 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3223: u = 99 + 3223*128 = 412643, B = 237682450, arrivals 158/101. -/
theorem cell6_arrivals :
    iter 158 237682450 = 1 ∧ iter 101 2139142049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237682450 ↔ P 2139142049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 237682450 ≠ iter k 2139142049 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3223: u = 35 + 3223*256 = 825123, B = 475270930, arrivals 132/159. -/
theorem cell7_arrivals :
    iter 132 475270930 = 1 ∧ iter 159 4277438369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475270930 ↔ P 4277438369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 475270930 ≠ iter k 4277438369 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3223: u = 419 + 3223*512 = 1650595, B = 950742802, arrivals 152/87. -/
theorem cell8_arrivals :
    iter 152 950742802 = 1 ∧ iter 87 8556685217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 950742802 ↔ P 8556685217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 950742802 ≠ iter k 8556685217 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3223: u = 675 + 3223*1024 = 3301027, B = 1901391634, arrivals 104/161. -/
theorem cell9_arrivals :
    iter 104 1901391634 = 1 ∧ iter 161 17112524705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1901391634 ↔ P 17112524705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1901391634 ≠ iter k 17112524705 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3223: u = 163 + 3223*2048 = 6600867, B = 3802099474, arrivals 151/162. -/
theorem cell10_arrivals :
    iter 151 3802099474 = 1 ∧ iter 162 34218895265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3802099474 ↔ P 34218895265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3802099474 ≠ iter k 34218895265 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3223: u = 1187 + 3223*4096 = 13202595, B = 7604694802, arrivals 171/201. -/
theorem cell11_arrivals :
    iter 171 7604694802 = 1 ∧ iter 201 68442253217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7604694802 ↔ P 68442253217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 200, value 2. -/
theorem cell11_meet : iter 200 7604694802 = iter 200 68442253217 := by
  decide +kernel
/-- Cell 12 at j = 3223: u = 7331 + 3223*8192 = 26410147, B = 15212244754, arrivals 91/202. -/
theorem cell12_arrivals :
    iter 91 15212244754 = 1 ∧ iter 202 136910202785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15212244754 ↔ P 136910202785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15212244754 ≠ iter k 136910202785 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3223: u = 3235 + 3223*16384 = 52808867, B = 30417907474, arrivals 154/135. -/
theorem cell13_arrivals :
    iter 154 30417907474 = 1 ∧ iter 135 273761167265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30417907474 ↔ P 273761167265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30417907474 ≠ iter k 273761167265 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3223: u = 11427 + 3223*32768 = 105622691, B = 60838670098, arrivals 193/139. -/
theorem cell14_arrivals :
    iter 193 60838670098 = 1 ∧ iter 139 547548030881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60838670098 ↔ P 547548030881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 192, value 2. -/
theorem cell14_meet : iter 192 60838670098 = iter 192 547548030881 := by
  decide +kernel
/-- Cell 16 at j = 3223: u = 27811 + 3223*131072 = 422472867, B = 243344371474, arrivals 157/157. -/
theorem cell16_arrivals :
    iter 157 243344371474 = 1 ∧ iter 157 2190099343265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243344371474 ↔ P 2190099343265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 57162710. -/
theorem cell16_meet : iter 39 243344371474 = iter 39 2190099343265 := by
  decide +kernel
/-- Cell 17 at j = 3223: u = 224419 + 3223*262144 = 845114531, B = 486785969938, arrivals 169/234. -/
theorem cell17_arrivals :
    iter 169 486785969938 = 1 ∧ iter 234 4381073729441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486785969938 ↔ P 4381073729441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 486785969938 ≠ iter k 4381073729441 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3223: u = 93347 + 3223*524288 = 1689873571, B = 973367176978, arrivals 200/178. -/
theorem cell18_arrivals :
    iter 200 973367176978 = 1 ∧ iter 178 8760304592801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 973367176978 ↔ P 8760304592801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 199, value 2. -/
theorem cell18_meet : iter 199 973367176978 = iter 199 8760304592801 := by
  decide +kernel
/-- Cell 28 at j = 3223: u = 409824419 + 3223*452984832 = 1460379937955, B = 841178844262162, arrivals 175/164. -/
theorem cell28_arrivals :
    iter 175 841178844262162 = 1 ∧ iter 164 7570609598359457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 841178844262162 ↔ P 7570609598359457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 841178844262162 ≠ iter k 7570609598359457 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3223: [5, 6, 7, 8, 9, 10, 12, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 118814482 ≠ iter k 1069330337 ∧
    iter k 237682450 ≠ iter k 2139142049 ∧
    iter k 475270930 ≠ iter k 4277438369 ∧
    iter k 950742802 ≠ iter k 8556685217 ∧
    iter k 1901391634 ≠ iter k 17112524705 ∧
    iter k 3802099474 ≠ iter k 34218895265 ∧
    iter k 15212244754 ≠ iter k 136910202785 ∧
    iter k 30417907474 ≠ iter k 273761167265 ∧
    iter k 486785969938 ≠ iter k 4381073729441 ∧
    iter k 841178844262162 ≠ iter k 7570609598359457 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3223

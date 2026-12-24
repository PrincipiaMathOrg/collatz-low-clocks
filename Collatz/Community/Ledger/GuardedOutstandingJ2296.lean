set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2296.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2296, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2296 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2296.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2296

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










/-- Cell 0 at j = 2296: u = 0 + 2296*2 = 4592, B = 2645074, arrivals 85/69. -/
theorem cell0_arrivals :
    iter 85 2645074 = 1 ∧ iter 69 23805665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2645074 ↔ P 23805665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 84, value 2. -/
theorem cell0_meet : iter 84 2645074 = iter 84 23805665 := by
  decide +kernel
/-- Cell 1 at j = 2296: u = 1 + 2296*4 = 9185, B = 5290642, arrivals 208/124. -/
theorem cell1_arrivals :
    iter 208 5290642 = 1 ∧ iter 124 47615777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5290642 ↔ P 47615777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 207, value 2. -/
theorem cell1_meet : iter 207 5290642 = iter 207 47615777 := by
  decide +kernel
/-- Cell 2 at j = 2296: u = 7 + 2296*8 = 18375, B = 10584082, arrivals 98/171. -/
theorem cell2_arrivals :
    iter 98 10584082 = 1 ∧ iter 171 95256737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10584082 ↔ P 95256737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10584082 ≠ iter k 95256737 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2296: u = 11 + 2296*16 = 36747, B = 21166354, arrivals 72/172. -/
theorem cell3_arrivals :
    iter 72 21166354 = 1 ∧ iter 172 190497185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21166354 ↔ P 190497185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 171, value 2. -/
theorem cell3_meet : iter 171 21166354 = iter 171 190497185 := by
  decide +kernel
/-- Cell 4 at j = 2296: u = 19 + 2296*32 = 73491, B = 42330898, arrivals 116/89. -/
theorem cell4_arrivals :
    iter 116 42330898 = 1 ∧ iter 89 380978081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42330898 ↔ P 380978081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 42330898 ≠ iter k 380978081 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2296: u = 3 + 2296*64 = 146947, B = 84641554, arrivals 120/120. -/
theorem cell5_arrivals :
    iter 120 84641554 = 1 ∧ iter 120 761773985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84641554 ↔ P 761773985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 50, value 191090. -/
theorem cell5_meet : iter 50 84641554 = iter 50 761773985 := by
  decide +kernel
/-- Cell 6 at j = 2296: u = 99 + 2296*128 = 293987, B = 169336594, arrivals 129/213. -/
theorem cell6_arrivals :
    iter 129 169336594 = 1 ∧ iter 213 1524029345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169336594 ↔ P 1524029345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 212, value 2. -/
theorem cell6_meet : iter 212 169336594 = iter 212 1524029345 := by
  decide +kernel
/-- Cell 7 at j = 2296: u = 35 + 2296*256 = 587811, B = 338579218, arrivals 214/214. -/
theorem cell7_arrivals :
    iter 214 338579218 = 1 ∧ iter 214 3047212961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338579218 ↔ P 3047212961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 33896153. -/
theorem cell7_meet : iter 16 338579218 = iter 16 3047212961 := by
  decide +kernel
/-- Cell 8 at j = 2296: u = 419 + 2296*512 = 1175971, B = 677359378, arrivals 123/123. -/
theorem cell8_arrivals :
    iter 123 677359378 = 1 ∧ iter 123 6096234401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 677359378 ↔ P 6096234401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 50859317. -/
theorem cell8_meet : iter 18 677359378 = iter 18 6096234401 := by
  decide +kernel
/-- Cell 9 at j = 2296: u = 675 + 2296*1024 = 2351779, B = 1354624786, arrivals 216/216. -/
theorem cell9_arrivals :
    iter 216 1354624786 = 1 ∧ iter 216 12191623073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1354624786 ↔ P 12191623073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 12068318. -/
theorem cell9_meet : iter 29 1354624786 = iter 29 12191623073 := by
  decide +kernel
/-- Cell 10 at j = 2296: u = 163 + 2296*2048 = 4702371, B = 2708565778, arrivals 95/141. -/
theorem cell10_arrivals :
    iter 95 2708565778 = 1 ∧ iter 141 24377092001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2708565778 ↔ P 24377092001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 140, value 2. -/
theorem cell10_meet : iter 140 2708565778 = iter 140 24377092001 := by
  decide +kernel
/-- Cell 11 at j = 2296: u = 1187 + 2296*4096 = 9405603, B = 5417627410, arrivals 218/134. -/
theorem cell11_arrivals :
    iter 218 5417627410 = 1 ∧ iter 134 48758646689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5417627410 ↔ P 48758646689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 217, value 2. -/
theorem cell11_meet : iter 217 5417627410 = iter 217 48758646689 := by
  decide +kernel
/-- Cell 12 at j = 2296: u = 7331 + 2296*8192 = 18816163, B = 10838109970, arrivals 143/208. -/
theorem cell12_arrivals :
    iter 143 10838109970 = 1 ∧ iter 208 97542989729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10838109970 ↔ P 97542989729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10838109970 ≠ iter k 97542989729 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2296: u = 3235 + 2296*16384 = 37620899, B = 21669637906, arrivals 182/128. -/
theorem cell13_arrivals :
    iter 182 21669637906 = 1 ∧ iter 128 195026741153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21669637906 ↔ P 195026741153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 181, value 2. -/
theorem cell13_meet : iter 181 21669637906 = iter 181 195026741153 := by
  decide +kernel
/-- Cell 14 at j = 2296: u = 11427 + 2296*32768 = 75246755, B = 43342130962, arrivals 145/148. -/
theorem cell14_arrivals :
    iter 145 43342130962 = 1 ∧ iter 148 390079178657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43342130962 ↔ P 390079178657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 43342130962 ≠ iter k 390079178657 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2296: u = 27811 + 2296*131072 = 300969123, B = 173358214930, arrivals 185/131. -/
theorem cell16_arrivals :
    iter 185 173358214930 = 1 ∧ iter 131 1560223934369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173358214930 ↔ P 1560223934369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 184, value 2. -/
theorem cell16_meet : iter 184 173358214930 = iter 184 1560223934369 := by
  decide +kernel
/-- Cell 17 at j = 2296: u = 224419 + 2296*262144 = 602107043, B = 346813656850, arrivals 116/116. -/
theorem cell17_arrivals :
    iter 116 346813656850 = 1 ∧ iter 116 3121322911649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346813656850 ↔ P 3121322911649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 89, value 183926. -/
theorem cell17_meet : iter 89 346813656850 = iter 89 3121322911649 := by
  decide +kernel
/-- Cell 18 at j = 2296: u = 93347 + 2296*524288 = 1203858595, B = 693422550802, arrivals 133/133. -/
theorem cell18_arrivals :
    iter 133 693422550802 = 1 ∧ iter 133 6240802957217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 693422550802 ↔ P 6240802957217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 110, value 1154. -/
theorem cell18_meet : iter 110 693422550802 = iter 110 6240802957217 := by
  decide +kernel
/-- Cell 28 at j = 2296: u = 409824419 + 2296*452984832 = 1040462998691, B = 599306687246098, arrivals 157/192. -/
theorem cell28_arrivals :
    iter 157 599306687246098 = 1 ∧ iter 192 5393760185214881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599306687246098 ↔ P 5393760185214881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 599306687246098 ≠ iter k 5393760185214881 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2296: [2, 4, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10584082 ≠ iter k 95256737 ∧
    iter k 42330898 ≠ iter k 380978081 ∧
    iter k 10838109970 ≠ iter k 97542989729 ∧
    iter k 43342130962 ≠ iter k 390079178657 ∧
    iter k 599306687246098 ≠ iter k 5393760185214881 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2296

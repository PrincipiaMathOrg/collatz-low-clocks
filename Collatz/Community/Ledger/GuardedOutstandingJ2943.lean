set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2943.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2943, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2943 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2943.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2943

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










/-- Cell 0 at j = 2943: u = 0 + 2943*2 = 5886, B = 3390418, arrivals 144/144. -/
theorem cell0_arrivals :
    iter 144 3390418 = 1 ∧ iter 144 30513761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3390418 ↔ P 30513761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 26, value 241643. -/
theorem cell0_meet : iter 26 3390418 = iter 26 30513761 := by
  decide +kernel
/-- Cell 1 at j = 2943: u = 1 + 2943*4 = 11773, B = 6781330, arrivals 164/61. -/
theorem cell1_arrivals :
    iter 164 6781330 = 1 ∧ iter 61 61031969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6781330 ↔ P 61031969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6781330 ≠ iter k 61031969 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2943: u = 7 + 2943*8 = 23551, B = 13565458, arrivals 165/119. -/
theorem cell2_arrivals :
    iter 165 13565458 = 1 ∧ iter 119 122089121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13565458 ↔ P 122089121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 164, value 2. -/
theorem cell2_meet : iter 164 13565458 = iter 164 122089121 := by
  decide +kernel
/-- Cell 3 at j = 2943: u = 11 + 2943*16 = 47099, B = 27129106, arrivals 93/147. -/
theorem cell3_arrivals :
    iter 93 27129106 = 1 ∧ iter 147 244161953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27129106 ↔ P 244161953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 146, value 2. -/
theorem cell3_meet : iter 146 27129106 = iter 146 244161953 := by
  decide +kernel
/-- Cell 4 at j = 2943: u = 19 + 2943*32 = 94195, B = 54256402, arrivals 94/205. -/
theorem cell4_arrivals :
    iter 94 54256402 = 1 ∧ iter 205 488307617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54256402 ↔ P 488307617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 54256402 ≠ iter k 488307617 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2943: u = 3 + 2943*64 = 188355, B = 108492562, arrivals 168/168. -/
theorem cell5_arrivals :
    iter 168 108492562 = 1 ∧ iter 168 976433057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108492562 ↔ P 976433057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 7732460. -/
theorem cell5_meet : iter 26 108492562 = iter 26 976433057 := by
  decide +kernel
/-- Cell 6 at j = 2943: u = 99 + 2943*128 = 376803, B = 217038610, arrivals 207/123. -/
theorem cell6_arrivals :
    iter 207 217038610 = 1 ∧ iter 123 1953347489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217038610 ↔ P 1953347489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 206, value 2. -/
theorem cell6_meet : iter 206 217038610 = iter 206 1953347489 := by
  decide +kernel
/-- Cell 7 at j = 2943: u = 35 + 2943*256 = 753443, B = 433983250, arrivals 170/170. -/
theorem cell7_arrivals :
    iter 170 433983250 = 1 ∧ iter 170 3905849249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433983250 ↔ P 3905849249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 97756490. -/
theorem cell7_meet : iter 18 433983250 = iter 18 3905849249 := by
  decide +kernel
/-- Cell 8 at j = 2943: u = 419 + 2943*512 = 1507235, B = 868167442, arrivals 114/190. -/
theorem cell8_arrivals :
    iter 114 868167442 = 1 ∧ iter 190 7813506977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 868167442 ↔ P 7813506977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 189, value 2. -/
theorem cell8_meet : iter 189 868167442 = iter 189 7813506977 := by
  decide +kernel
/-- Cell 9 at j = 2943: u = 675 + 2943*1024 = 3014307, B = 1736240914, arrivals 99/99. -/
theorem cell9_arrivals :
    iter 99 1736240914 = 1 ∧ iter 99 15626168225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1736240914 ↔ P 15626168225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 63, value 479. -/
theorem cell9_meet : iter 63 1736240914 = iter 63 15626168225 := by
  decide +kernel
/-- Cell 10 at j = 2943: u = 163 + 2943*2048 = 6027427, B = 3471798034, arrivals 173/154. -/
theorem cell10_arrivals :
    iter 173 3471798034 = 1 ∧ iter 154 31246182305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3471798034 ↔ P 31246182305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3471798034 ≠ iter k 31246182305 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2943: u = 1187 + 2943*4096 = 12055715, B = 6944091922, arrivals 117/193. -/
theorem cell11_arrivals :
    iter 117 6944091922 = 1 ∧ iter 193 62496827297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6944091922 ↔ P 62496827297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 192, value 2. -/
theorem cell11_meet : iter 192 6944091922 = iter 192 62496827297 := by
  decide +kernel
/-- Cell 12 at j = 2943: u = 7331 + 2943*8192 = 24116387, B = 13891038994, arrivals 102/137. -/
theorem cell12_arrivals :
    iter 102 13891038994 = 1 ∧ iter 137 125019350945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13891038994 ↔ P 125019350945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13891038994 ≠ iter k 125019350945 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2943: u = 3235 + 2943*16384 = 48221347, B = 27775495954, arrivals 176/160. -/
theorem cell13_arrivals :
    iter 176 27775495954 = 1 ∧ iter 160 249979463585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27775495954 ↔ P 249979463585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 175, value 2. -/
theorem cell13_meet : iter 175 27775495954 = iter 175 249979463585 := by
  decide +kernel
/-- Cell 14 at j = 2943: u = 11427 + 2943*32768 = 96447651, B = 55553847058, arrivals 177/177. -/
theorem cell14_arrivals :
    iter 177 55553847058 = 1 ∧ iter 177 499984623521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55553847058 ↔ P 499984623521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 111, value 47. -/
theorem cell14_meet : iter 111 55553847058 = iter 111 499984623521 := by
  decide +kernel
/-- Cell 16 at j = 2943: u = 27811 + 2943*131072 = 385772707, B = 222205079314, arrivals 163/179. -/
theorem cell16_arrivals :
    iter 163 222205079314 = 1 ∧ iter 179 1999845713825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222205079314 ↔ P 1999845713825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 178, value 2. -/
theorem cell16_meet : iter 178 222205079314 = iter 178 1999845713825 := by
  decide +kernel
/-- Cell 17 at j = 2943: u = 224419 + 2943*262144 = 771714211, B = 444507385618, arrivals 180/199. -/
theorem cell17_arrivals :
    iter 180 444507385618 = 1 ∧ iter 199 4000566470561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444507385618 ↔ P 4000566470561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 444507385618 ≠ iter k 4000566470561 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2943: u = 93347 + 2943*524288 = 1543072931, B = 888810008338, arrivals 143/162. -/
theorem cell18_arrivals :
    iter 143 888810008338 = 1 ∧ iter 162 7999290075041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 888810008338 ↔ P 7999290075041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 888810008338 ≠ iter k 7999290075041 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2943: u = 409824419 + 2943*452984832 = 1333544184995, B = 768121450557202, arrivals 148/330. -/
theorem cell28_arrivals :
    iter 148 768121450557202 = 1 ∧ iter 330 6913093055014817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 768121450557202 ↔ P 6913093055014817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 329, value 2. -/
theorem cell28_meet : iter 329 768121450557202 = iter 329 6913093055014817 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2943: [1, 4, 10, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6781330 ≠ iter k 61031969 ∧
    iter k 54256402 ≠ iter k 488307617 ∧
    iter k 3471798034 ≠ iter k 31246182305 ∧
    iter k 13891038994 ≠ iter k 125019350945 ∧
    iter k 444507385618 ≠ iter k 4000566470561 ∧
    iter k 888810008338 ≠ iter k 7999290075041 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2943

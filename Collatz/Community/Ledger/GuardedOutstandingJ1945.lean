set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1945.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1945, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1945 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1945.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1945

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










/-- Cell 0 at j = 1945: u = 0 + 1945*2 = 3890, B = 2240722, arrivals 137/164. -/
theorem cell0_arrivals :
    iter 137 2240722 = 1 ∧ iter 164 20166497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2240722 ↔ P 20166497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2240722 ≠ iter k 20166497 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1945: u = 1 + 1945*4 = 7781, B = 4481938, arrivals 81/108. -/
theorem cell1_arrivals :
    iter 81 4481938 = 1 ∧ iter 108 40337441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4481938 ↔ P 40337441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4481938 ≠ iter k 40337441 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1945: u = 7 + 1945*8 = 15567, B = 8966674, arrivals 120/185. -/
theorem cell2_arrivals :
    iter 120 8966674 = 1 ∧ iter 185 80700065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8966674 ↔ P 80700065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8966674 ≠ iter k 80700065 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1945: u = 11 + 1945*16 = 31131, B = 17931538, arrivals 102/148. -/
theorem cell3_arrivals :
    iter 102 17931538 = 1 ∧ iter 148 161383841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17931538 ↔ P 161383841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 147, value 2. -/
theorem cell3_meet : iter 147 17931538 = iter 147 161383841 := by
  decide +kernel
/-- Cell 4 at j = 1945: u = 19 + 1945*32 = 62259, B = 35861266, arrivals 114/233. -/
theorem cell4_arrivals :
    iter 114 35861266 = 1 ∧ iter 233 322751393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35861266 ↔ P 322751393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35861266 ≠ iter k 322751393 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1945: u = 3 + 1945*64 = 124483, B = 71702290, arrivals 188/85. -/
theorem cell5_arrivals :
    iter 188 71702290 = 1 ∧ iter 85 645320609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71702290 ↔ P 645320609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 71702290 ≠ iter k 645320609 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1945: u = 99 + 1945*128 = 249059, B = 143458066, arrivals 189/170. -/
theorem cell6_arrivals :
    iter 189 143458066 = 1 ∧ iter 170 1291122593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143458066 ↔ P 1291122593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 143458066 ≠ iter k 1291122593 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1945: u = 35 + 1945*256 = 497955, B = 286822162, arrivals 171/171. -/
theorem cell7_arrivals :
    iter 171 286822162 = 1 ∧ iter 171 2581399457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286822162 ↔ P 2581399457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 43071905. -/
theorem cell7_meet : iter 17 286822162 = iter 17 2581399457 := by
  decide +kernel
/-- Cell 8 at j = 1945: u = 419 + 1945*512 = 996259, B = 573845266, arrivals 172/107. -/
theorem cell8_arrivals :
    iter 172 573845266 = 1 ∧ iter 107 5164607393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573845266 ↔ P 5164607393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 573845266 ≠ iter k 5164607393 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1945: u = 675 + 1945*1024 = 1992355, B = 1147596562, arrivals 173/127. -/
theorem cell9_arrivals :
    iter 173 1147596562 = 1 ∧ iter 127 10328369057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1147596562 ↔ P 10328369057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 172, value 2. -/
theorem cell9_meet : iter 172 1147596562 = iter 172 10328369057 := by
  decide +kernel
/-- Cell 10 at j = 1945: u = 163 + 1945*2048 = 3983523, B = 2294509330, arrivals 109/155. -/
theorem cell10_arrivals :
    iter 109 2294509330 = 1 ∧ iter 155 20650583969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2294509330 ↔ P 20650583969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 154, value 2. -/
theorem cell10_meet : iter 154 2294509330 = iter 154 20650583969 := by
  decide +kernel
/-- Cell 11 at j = 1945: u = 1187 + 1945*4096 = 7967907, B = 4589514514, arrivals 240/240. -/
theorem cell11_arrivals :
    iter 240 4589514514 = 1 ∧ iter 240 41305630625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4589514514 ↔ P 41305630625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 109034309. -/
theorem cell11_meet : iter 26 4589514514 = iter 26 41305630625 := by
  decide +kernel
/-- Cell 12 at j = 1945: u = 7331 + 1945*8192 = 15940771, B = 9181884178, arrivals 195/195. -/
theorem cell12_arrivals :
    iter 195 9181884178 = 1 ∧ iter 195 82636957601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9181884178 ↔ P 82636957601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 114, value 695. -/
theorem cell12_meet : iter 114 9181884178 = iter 114 82636957601 := by
  decide +kernel
/-- Cell 13 at j = 1945: u = 3235 + 1945*16384 = 31870115, B = 18357186322, arrivals 123/158. -/
theorem cell13_arrivals :
    iter 123 18357186322 = 1 ∧ iter 158 165214676897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18357186322 ↔ P 165214676897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18357186322 ≠ iter k 165214676897 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1945: u = 11427 + 1945*32768 = 63745187, B = 36717227794, arrivals 243/243. -/
theorem cell14_arrivals :
    iter 243 36717227794 = 1 ∧ iter 243 330455050145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36717227794 ↔ P 330455050145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 47, value 1989454304. -/
theorem cell14_meet : iter 47 36717227794 = iter 47 330455050145 := by
  decide +kernel
/-- Cell 16 at j = 1945: u = 27811 + 1945*131072 = 254962851, B = 146858602258, arrivals 199/199. -/
theorem cell16_arrivals :
    iter 199 146858602258 = 1 ∧ iter 199 1321727420321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146858602258 ↔ P 1321727420321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 78, value 656399. -/
theorem cell16_meet : iter 78 146858602258 = iter 78 1321727420321 := by
  decide +kernel
/-- Cell 17 at j = 1945: u = 224419 + 1945*262144 = 510094499, B = 293814431506, arrivals 162/181. -/
theorem cell17_arrivals :
    iter 162 293814431506 = 1 ∧ iter 181 2644329883553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293814431506 ↔ P 2644329883553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 293814431506 ≠ iter k 2644329883553 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1945: u = 93347 + 1945*524288 = 1019833507, B = 587424100114, arrivals 201/201. -/
theorem cell18_arrivals :
    iter 201 587424100114 = 1 ∧ iter 201 5286816901025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587424100114 ↔ P 5286816901025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 85, value 20513. -/
theorem cell18_meet : iter 85 587424100114 = iter 85 5286816901025 := by
  decide +kernel
/-- Cell 28 at j = 1945: u = 409824419 + 1945*452984832 = 881465322659, B = 507724025851666, arrivals 168/168. -/
theorem cell28_arrivals :
    iter 168 507724025851666 = 1 ∧ iter 168 4569516232664993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507724025851666 ↔ P 4569516232664993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 106014847241. -/
theorem cell28_meet : iter 36 507724025851666 = iter 36 4569516232664993 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1945: [0, 1, 2, 4, 5, 6, 8, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2240722 ≠ iter k 20166497 ∧
    iter k 4481938 ≠ iter k 40337441 ∧
    iter k 8966674 ≠ iter k 80700065 ∧
    iter k 35861266 ≠ iter k 322751393 ∧
    iter k 71702290 ≠ iter k 645320609 ∧
    iter k 143458066 ≠ iter k 1291122593 ∧
    iter k 573845266 ≠ iter k 5164607393 ∧
    iter k 18357186322 ≠ iter k 165214676897 ∧
    iter k 293814431506 ≠ iter k 2644329883553 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1945

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 791.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 791, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 791 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 791.  For the 14 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ791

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










/-- Cell 0 at j = 791: u = 0 + 791*2 = 1582, B = 911314, arrivals 58/85. -/
theorem cell0_arrivals :
    iter 58 911314 = 1 ∧ iter 85 8201825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 911314 ↔ P 8201825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 911314 ≠ iter k 8201825 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 791: u = 1 + 791*4 = 3165, B = 1823122, arrivals 48/127. -/
theorem cell1_arrivals :
    iter 48 1823122 = 1 ∧ iter 127 16408097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1823122 ↔ P 16408097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1823122 ≠ iter k 16408097 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 791: u = 7 + 791*8 = 6335, B = 3649042, arrivals 152/152. -/
theorem cell2_arrivals :
    iter 152 3649042 = 1 ∧ iter 152 32841377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3649042 ↔ P 32841377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 20, value 616472. -/
theorem cell2_meet : iter 20 3649042 = iter 20 32841377 := by
  decide +kernel
/-- Cell 3 at j = 791: u = 11 + 791*16 = 12667, B = 7296274, arrivals 126/145. -/
theorem cell3_arrivals :
    iter 126 7296274 = 1 ∧ iter 145 65666465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7296274 ↔ P 65666465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7296274 ≠ iter k 65666465 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 791: u = 19 + 791*32 = 25331, B = 14590738, arrivals 62/127. -/
theorem cell4_arrivals :
    iter 62 14590738 = 1 ∧ iter 127 131316641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14590738 ↔ P 131316641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 14590738 ≠ iter k 131316641 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 791: u = 3 + 791*64 = 50627, B = 29161234, arrivals 147/82. -/
theorem cell5_arrivals :
    iter 147 29161234 = 1 ∧ iter 82 262451105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29161234 ↔ P 262451105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 29161234 ≠ iter k 262451105 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 791: u = 99 + 791*128 = 101347, B = 58375954, arrivals 148/137. -/
theorem cell6_arrivals :
    iter 148 58375954 = 1 ∧ iter 137 525383585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58375954 ↔ P 525383585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 58375954 ≠ iter k 525383585 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 791: u = 35 + 791*256 = 202531, B = 116657938, arrivals 81/130. -/
theorem cell7_arrivals :
    iter 81 116657938 = 1 ∧ iter 130 1049921441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116657938 ↔ P 1049921441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 116657938 ≠ iter k 1049921441 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 791: u = 419 + 791*512 = 405411, B = 233516818, arrivals 82/139. -/
theorem cell8_arrivals :
    iter 82 233516818 = 1 ∧ iter 139 2101651361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233516818 ↔ P 2101651361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 233516818 ≠ iter k 2101651361 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 791: u = 675 + 791*1024 = 810659, B = 466939666, arrivals 86/167. -/
theorem cell9_arrivals :
    iter 86 466939666 = 1 ∧ iter 167 4202456993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466939666 ↔ P 4202456993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 466939666 ≠ iter k 4202456993 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 791: u = 163 + 791*2048 = 1620131, B = 933195538, arrivals 179/225. -/
theorem cell10_arrivals :
    iter 179 933195538 = 1 ∧ iter 225 8398759841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 933195538 ↔ P 8398759841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 224, value 2. -/
theorem cell10_meet : iter 224 933195538 = iter 224 8398759841 := by
  decide +kernel
/-- Cell 11 at j = 791: u = 1187 + 791*4096 = 3241123, B = 1866886930, arrivals 226/153. -/
theorem cell11_arrivals :
    iter 226 1866886930 = 1 ∧ iter 153 16801982369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1866886930 ↔ P 16801982369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1866886930 ≠ iter k 16801982369 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 791: u = 7331 + 791*8192 = 6487203, B = 3736629010, arrivals 227/154. -/
theorem cell12_arrivals :
    iter 227 3736629010 = 1 ∧ iter 154 33629661089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3736629010 ↔ P 33629661089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3736629010 ≠ iter k 33629661089 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 791: u = 3235 + 791*16384 = 12962979, B = 7466675986, arrivals 139/139. -/
theorem cell13_arrivals :
    iter 139 7466675986 = 1 ∧ iter 139 67200083873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7466675986 ↔ P 67200083873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 51, value 25285493. -/
theorem cell13_meet : iter 51 7466675986 = iter 51 67200083873 := by
  decide +kernel
/-- Cell 14 at j = 791: u = 11427 + 791*32768 = 25930915, B = 14936207122, arrivals 88/156. -/
theorem cell14_arrivals :
    iter 88 14936207122 = 1 ∧ iter 156 134425864097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14936207122 ↔ P 134425864097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 155, value 2. -/
theorem cell14_meet : iter 155 14936207122 = iter 155 134425864097 := by
  decide +kernel
/-- Cell 16 at j = 791: u = 27811 + 791*131072 = 103705763, B = 59734519570, arrivals 139/142. -/
theorem cell16_arrivals :
    iter 139 59734519570 = 1 ∧ iter 142 537610676129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59734519570 ↔ P 537610676129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 59734519570 ≠ iter k 537610676129 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 791: u = 224419 + 791*262144 = 207580323, B = 119566266130, arrivals 129/232. -/
theorem cell17_arrivals :
    iter 129 119566266130 = 1 ∧ iter 232 1076096395169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119566266130 ↔ P 1076096395169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 119566266130 ≠ iter k 1076096395169 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 791: u = 93347 + 791*524288 = 414805155, B = 238927769362, arrivals 168/233. -/
theorem cell18_arrivals :
    iter 168 238927769362 = 1 ∧ iter 233 2150349924257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238927769362 ↔ P 2150349924257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 238927769362 ≠ iter k 2150349924257 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 791: u = 409824419 + 791*452984832 = 358720826531, B = 206623196081938, arrivals 165/165. -/
theorem cell28_arrivals :
    iter 165 206623196081938 = 1 ∧ iter 165 1859608764737441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206623196081938 ↔ P 1859608764737441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 32357824508. -/
theorem cell28_meet : iter 38 206623196081938 = iter 38 1859608764737441 := by
  decide +kernel
/-- The 14 opposite-parity cells at j = 791: [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 911314 ≠ iter k 8201825 ∧
    iter k 1823122 ≠ iter k 16408097 ∧
    iter k 7296274 ≠ iter k 65666465 ∧
    iter k 14590738 ≠ iter k 131316641 ∧
    iter k 29161234 ≠ iter k 262451105 ∧
    iter k 58375954 ≠ iter k 525383585 ∧
    iter k 116657938 ≠ iter k 1049921441 ∧
    iter k 233516818 ≠ iter k 2101651361 ∧
    iter k 466939666 ≠ iter k 4202456993 ∧
    iter k 1866886930 ≠ iter k 16801982369 ∧
    iter k 3736629010 ≠ iter k 33629661089 ∧
    iter k 59734519570 ≠ iter k 537610676129 ∧
    iter k 119566266130 ≠ iter k 1076096395169 ∧
    iter k 238927769362 ≠ iter k 2150349924257 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ791

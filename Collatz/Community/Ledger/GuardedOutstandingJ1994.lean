set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1994.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1994, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1994 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1994.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1994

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










/-- Cell 0 at j = 1994: u = 0 + 1994*2 = 3988, B = 2297170, arrivals 80/126. -/
theorem cell0_arrivals :
    iter 80 2297170 = 1 ∧ iter 126 20674529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2297170 ↔ P 20674529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 125, value 2. -/
theorem cell0_meet : iter 125 2297170 = iter 125 20674529 := by
  decide +kernel
/-- Cell 1 at j = 1994: u = 1 + 1994*4 = 7977, B = 4594834, arrivals 46/184. -/
theorem cell1_arrivals :
    iter 46 4594834 = 1 ∧ iter 184 41353505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4594834 ↔ P 41353505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 183, value 2. -/
theorem cell1_meet : iter 183 4594834 = iter 183 41353505 := by
  decide +kernel
/-- Cell 2 at j = 1994: u = 7 + 1994*8 = 15959, B = 9192466, arrivals 47/139. -/
theorem cell2_arrivals :
    iter 47 9192466 = 1 ∧ iter 139 82732193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9192466 ↔ P 82732193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 138, value 2. -/
theorem cell2_meet : iter 138 9192466 = iter 138 82732193 := by
  decide +kernel
/-- Cell 3 at j = 1994: u = 11 + 1994*16 = 31915, B = 18383122, arrivals 83/110. -/
theorem cell3_arrivals :
    iter 83 18383122 = 1 ∧ iter 110 165448097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18383122 ↔ P 165448097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18383122 ≠ iter k 165448097 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1994: u = 19 + 1994*32 = 63827, B = 36764434, arrivals 111/122. -/
theorem cell4_arrivals :
    iter 111 36764434 = 1 ∧ iter 122 330879905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36764434 ↔ P 330879905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 36764434 ≠ iter k 330879905 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1994: u = 3 + 1994*64 = 127619, B = 73508626, arrivals 131/150. -/
theorem cell5_arrivals :
    iter 131 73508626 = 1 ∧ iter 150 661577633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73508626 ↔ P 661577633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 73508626 ≠ iter k 661577633 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1994: u = 99 + 1994*128 = 255331, B = 147070738, arrivals 281/124. -/
theorem cell6_arrivals :
    iter 281 147070738 = 1 ∧ iter 124 1323636641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147070738 ↔ P 1323636641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 147070738 ≠ iter k 1323636641 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1994: u = 35 + 1994*256 = 510499, B = 294047506, arrivals 87/87. -/
theorem cell7_arrivals :
    iter 87 294047506 = 1 ∧ iter 87 2646427553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294047506 ↔ P 2646427553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 31, value 1964747. -/
theorem cell7_meet : iter 31 294047506 = iter 31 2646427553 := by
  decide +kernel
/-- Cell 8 at j = 1994: u = 419 + 1994*512 = 1021347, B = 588295954, arrivals 199/126. -/
theorem cell8_arrivals :
    iter 199 588295954 = 1 ∧ iter 126 5294663585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588295954 ↔ P 5294663585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 588295954 ≠ iter k 5294663585 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1994: u = 675 + 1994*1024 = 2042531, B = 1176497938, arrivals 165/116. -/
theorem cell9_arrivals :
    iter 165 1176497938 = 1 ∧ iter 116 10588481441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1176497938 ↔ P 10588481441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1176497938 ≠ iter k 10588481441 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1994: u = 163 + 1994*2048 = 4083875, B = 2352312082, arrivals 220/136. -/
theorem cell10_arrivals :
    iter 220 2352312082 = 1 ∧ iter 136 21170808737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2352312082 ↔ P 21170808737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 219, value 2. -/
theorem cell10_meet : iter 219 2352312082 = iter 219 21170808737 := by
  decide +kernel
/-- Cell 11 at j = 1994: u = 1187 + 1994*4096 = 8168611, B = 4705120018, arrivals 194/156. -/
theorem cell11_arrivals :
    iter 194 4705120018 = 1 ∧ iter 156 42346080161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4705120018 ↔ P 42346080161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 193, value 2. -/
theorem cell11_meet : iter 193 4705120018 = iter 193 42346080161 := by
  decide +kernel
/-- Cell 12 at j = 1994: u = 7331 + 1994*8192 = 16342179, B = 9413095186, arrivals 149/176. -/
theorem cell12_arrivals :
    iter 149 9413095186 = 1 ∧ iter 176 84717856673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9413095186 ↔ P 84717856673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9413095186 ≠ iter k 84717856673 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1994: u = 3235 + 1994*16384 = 32672931, B = 18819608338, arrivals 120/158. -/
theorem cell13_arrivals :
    iter 120 18819608338 = 1 ∧ iter 158 169376475041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18819608338 ↔ P 169376475041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 157, value 2. -/
theorem cell13_meet : iter 157 18819608338 = iter 157 169376475041 := by
  decide +kernel
/-- Cell 14 at j = 1994: u = 11427 + 1994*32768 = 65350819, B = 37642071826, arrivals 224/205. -/
theorem cell14_arrivals :
    iter 224 37642071826 = 1 ∧ iter 205 338778646433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37642071826 ↔ P 338778646433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 37642071826 ≠ iter k 338778646433 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1994: u = 27811 + 1994*131072 = 261385379, B = 150557978386, arrivals 88/207. -/
theorem cell16_arrivals :
    iter 88 150557978386 = 1 ∧ iter 207 1355021805473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150557978386 ↔ P 1355021805473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 150557978386 ≠ iter k 1355021805473 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1994: u = 224419 + 1994*262144 = 522939555, B = 301213183762, arrivals 154/208. -/
theorem cell17_arrivals :
    iter 154 301213183762 = 1 ∧ iter 208 2710918653857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301213183762 ↔ P 2710918653857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 207, value 2. -/
theorem cell17_meet : iter 207 301213183762 = iter 207 2710918653857 := by
  decide +kernel
/-- Cell 18 at j = 1994: u = 93347 + 1994*524288 = 1045523619, B = 602221604626, arrivals 125/209. -/
theorem cell18_arrivals :
    iter 125 602221604626 = 1 ∧ iter 209 5419994441633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602221604626 ↔ P 5419994441633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 208, value 2. -/
theorem cell18_meet : iter 208 602221604626 = iter 208 5419994441633 := by
  decide +kernel
/-- Cell 28 at j = 1994: u = 409824419 + 1994*452984832 = 903661579427, B = 520509069750034, arrivals 179/179. -/
theorem cell28_arrivals :
    iter 179 520509069750034 = 1 ∧ iter 179 4684581627750305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520509069750034 ↔ P 4684581627750305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 56, value 6120401492. -/
theorem cell28_meet : iter 56 520509069750034 = iter 56 4684581627750305 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1994: [3, 4, 5, 6, 8, 9, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18383122 ≠ iter k 165448097 ∧
    iter k 36764434 ≠ iter k 330879905 ∧
    iter k 73508626 ≠ iter k 661577633 ∧
    iter k 147070738 ≠ iter k 1323636641 ∧
    iter k 588295954 ≠ iter k 5294663585 ∧
    iter k 1176497938 ≠ iter k 10588481441 ∧
    iter k 9413095186 ≠ iter k 84717856673 ∧
    iter k 37642071826 ≠ iter k 338778646433 ∧
    iter k 150557978386 ≠ iter k 1355021805473 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1994

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3469.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3469, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3469 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3469.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3469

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










/-- Cell 0 at j = 3469: u = 0 + 3469*2 = 6938, B = 3996370, arrivals 141/79. -/
theorem cell0_arrivals :
    iter 141 3996370 = 1 ∧ iter 79 35967329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3996370 ↔ P 35967329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 140, value 2. -/
theorem cell0_meet : iter 140 3996370 = iter 140 35967329 := by
  decide +kernel
/-- Cell 1 at j = 3469: u = 1 + 3469*4 = 13877, B = 7993234, arrivals 96/253. -/
theorem cell1_arrivals :
    iter 96 7993234 = 1 ∧ iter 253 71939105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7993234 ↔ P 71939105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7993234 ≠ iter k 71939105 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3469: u = 7 + 3469*8 = 27759, B = 15989266, arrivals 143/143. -/
theorem cell2_arrivals :
    iter 143 15989266 = 1 ∧ iter 143 143903393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15989266 ↔ P 143903393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 64, value 14456. -/
theorem cell2_meet : iter 64 15989266 = iter 64 143903393 := by
  decide +kernel
/-- Cell 3 at j = 3469: u = 11 + 3469*16 = 55515, B = 31976722, arrivals 82/98. -/
theorem cell3_arrivals :
    iter 82 31976722 = 1 ∧ iter 98 287790497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31976722 ↔ P 287790497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 97, value 2. -/
theorem cell3_meet : iter 97 31976722 = iter 97 287790497 := by
  decide +kernel
/-- Cell 4 at j = 3469: u = 19 + 3469*32 = 111027, B = 63951634, arrivals 118/118. -/
theorem cell4_arrivals :
    iter 118 63951634 = 1 ∧ iter 118 575564705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63951634 ↔ P 575564705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 28, value 3418463. -/
theorem cell4_meet : iter 28 63951634 = iter 28 575564705 := by
  decide +kernel
/-- Cell 5 at j = 3469: u = 3 + 3469*64 = 222019, B = 127883026, arrivals 257/257. -/
theorem cell5_arrivals :
    iter 257 127883026 = 1 ∧ iter 257 1150947233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127883026 ↔ P 1150947233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 39, value 21899387. -/
theorem cell5_meet : iter 39 127883026 = iter 39 1150947233 := by
  decide +kernel
/-- Cell 6 at j = 3469: u = 99 + 3469*128 = 444131, B = 255819538, arrivals 85/85. -/
theorem cell6_arrivals :
    iter 85 255819538 = 1 ∧ iter 85 2302375841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255819538 ↔ P 2302375841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 480746. -/
theorem cell6_meet : iter 36 255819538 = iter 36 2302375841 := by
  decide +kernel
/-- Cell 7 at j = 3469: u = 35 + 3469*256 = 888099, B = 511545106, arrivals 102/156. -/
theorem cell7_arrivals :
    iter 102 511545106 = 1 ∧ iter 156 4603905953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511545106 ↔ P 4603905953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 155, value 2. -/
theorem cell7_meet : iter 155 511545106 = iter 155 4603905953 := by
  decide +kernel
/-- Cell 8 at j = 3469: u = 419 + 3469*512 = 1776547, B = 1023291154, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 1023291154 = 1 ∧ iter 149 9209620385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1023291154 ↔ P 9209620385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 54, value 144389. -/
theorem cell8_meet : iter 54 1023291154 = iter 54 9209620385 := by
  decide +kernel
/-- Cell 9 at j = 3469: u = 675 + 3469*1024 = 3552931, B = 2046488338, arrivals 158/158. -/
theorem cell9_arrivals :
    iter 158 2046488338 = 1 ∧ iter 158 18418395041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2046488338 ↔ P 18418395041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 79, value 4574. -/
theorem cell9_meet : iter 79 2046488338 = iter 79 18418395041 := by
  decide +kernel
/-- Cell 10 at j = 3469: u = 163 + 3469*2048 = 7104675, B = 4092292882, arrivals 151/140. -/
theorem cell10_arrivals :
    iter 151 4092292882 = 1 ∧ iter 140 36830635937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4092292882 ↔ P 36830635937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4092292882 ≠ iter k 36830635937 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3469: u = 1187 + 3469*4096 = 14210211, B = 8185081618, arrivals 274/274. -/
theorem cell11_arrivals :
    iter 274 8185081618 = 1 ∧ iter 274 73665734561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8185081618 ↔ P 73665734561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 138435353. -/
theorem cell11_meet : iter 36 8185081618 = iter 36 73665734561 := by
  decide +kernel
/-- Cell 12 at j = 3469: u = 7331 + 3469*8192 = 28425379, B = 16373018386, arrivals 153/107. -/
theorem cell12_arrivals :
    iter 153 16373018386 = 1 ∧ iter 107 147357165473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16373018386 ↔ P 147357165473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 152, value 2. -/
theorem cell12_meet : iter 152 16373018386 = iter 152 147357165473 := by
  decide +kernel
/-- Cell 13 at j = 3469: u = 3235 + 3469*16384 = 56839331, B = 32739454738, arrivals 143/162. -/
theorem cell13_arrivals :
    iter 143 32739454738 = 1 ∧ iter 162 294655092641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32739454738 ↔ P 294655092641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32739454738 ≠ iter k 294655092641 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3469: u = 11427 + 3469*32768 = 113683619, B = 65481764626, arrivals 220/220. -/
theorem cell14_arrivals :
    iter 220 65481764626 = 1 ∧ iter 220 589335881633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65481764626 ↔ P 589335881633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 41, value 934454495. -/
theorem cell14_meet : iter 41 65481764626 = iter 41 589335881633 := by
  decide +kernel
/-- Cell 16 at j = 3469: u = 27811 + 3469*131072 = 454716579, B = 261916749586, arrivals 146/230. -/
theorem cell16_arrivals :
    iter 146 261916749586 = 1 ∧ iter 230 2357250746273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261916749586 ↔ P 2357250746273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 229, value 2. -/
theorem cell16_meet : iter 229 261916749586 = iter 229 2357250746273 := by
  decide +kernel
/-- Cell 17 at j = 3469: u = 224419 + 3469*262144 = 909601955, B = 523930726162, arrivals 166/231. -/
theorem cell17_arrivals :
    iter 166 523930726162 = 1 ∧ iter 231 4715376535457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523930726162 ↔ P 4715376535457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 523930726162 ≠ iter k 4715376535457 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3469: u = 93347 + 3469*524288 = 1818848419, B = 1047656689426, arrivals 148/270. -/
theorem cell18_arrivals :
    iter 148 1047656689426 = 1 ∧ iter 270 9428910204833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1047656689426 ↔ P 9428910204833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 269, value 2. -/
theorem cell18_meet : iter 269 1047656689426 = iter 269 9428910204833 := by
  decide +kernel
/-- Cell 28 at j = 3469: u = 409824419 + 3469*452984832 = 1571814206627, B = 905364983017234, arrivals 237/237. -/
theorem cell28_arrivals :
    iter 237 905364983017234 = 1 ∧ iter 237 8148284847155105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 905364983017234 ↔ P 8148284847155105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 195, value 27884. -/
theorem cell28_meet : iter 195 905364983017234 = iter 195 8148284847155105 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3469: [1, 10, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7993234 ≠ iter k 71939105 ∧
    iter k 4092292882 ≠ iter k 36830635937 ∧
    iter k 32739454738 ≠ iter k 294655092641 ∧
    iter k 523930726162 ≠ iter k 4715376535457 :=
  ⟨cell1_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3469

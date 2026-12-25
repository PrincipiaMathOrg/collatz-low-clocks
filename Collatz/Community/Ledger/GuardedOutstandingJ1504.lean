set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1504.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1504, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1504 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1504.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1504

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










/-- Cell 0 at j = 1504: u = 0 + 1504*2 = 3008, B = 1732690, arrivals 70/108. -/
theorem cell0_arrivals :
    iter 70 1732690 = 1 ∧ iter 108 15594209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1732690 ↔ P 15594209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 107, value 2. -/
theorem cell0_meet : iter 107 1732690 = iter 107 15594209 := by
  decide +kernel
/-- Cell 1 at j = 1504: u = 1 + 1504*4 = 6017, B = 3465874, arrivals 125/87. -/
theorem cell1_arrivals :
    iter 125 3465874 = 1 ∧ iter 87 31192865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3465874 ↔ P 31192865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 124, value 2. -/
theorem cell1_meet : iter 124 3465874 = iter 124 31192865 := by
  decide +kernel
/-- Cell 2 at j = 1504: u = 7 + 1504*8 = 12039, B = 6934546, arrivals 88/107. -/
theorem cell2_arrivals :
    iter 88 6934546 = 1 ∧ iter 107 62410913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6934546 ↔ P 62410913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6934546 ≠ iter k 62410913 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1504: u = 11 + 1504*16 = 24075, B = 13867282, arrivals 146/89. -/
theorem cell3_arrivals :
    iter 146 13867282 = 1 ∧ iter 89 124805537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13867282 ↔ P 124805537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13867282 ≠ iter k 124805537 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1504: u = 19 + 1504*32 = 48147, B = 27732754, arrivals 139/147. -/
theorem cell4_arrivals :
    iter 139 27732754 = 1 ∧ iter 147 249594785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27732754 ↔ P 249594785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 146, value 2. -/
theorem cell4_meet : iter 146 27732754 = iter 146 249594785 := by
  decide +kernel
/-- Cell 5 at j = 1504: u = 3 + 1504*64 = 96259, B = 55445266, arrivals 110/75. -/
theorem cell5_arrivals :
    iter 110 55445266 = 1 ∧ iter 75 499007393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55445266 ↔ P 499007393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 55445266 ≠ iter k 499007393 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1504: u = 99 + 1504*128 = 192611, B = 110944018, arrivals 92/111. -/
theorem cell6_arrivals :
    iter 92 110944018 = 1 ∧ iter 111 998496161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110944018 ↔ P 998496161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 110944018 ≠ iter k 998496161 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1504: u = 35 + 1504*256 = 385059, B = 221794066, arrivals 93/93. -/
theorem cell7_arrivals :
    iter 93 221794066 = 1 ∧ iter 93 1996146593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221794066 ↔ P 1996146593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 22204451. -/
theorem cell7_meet : iter 16 221794066 = iter 16 1996146593 := by
  decide +kernel
/-- Cell 8 at j = 1504: u = 419 + 1504*512 = 770467, B = 443789074, arrivals 94/94. -/
theorem cell8_arrivals :
    iter 94 443789074 = 1 ∧ iter 94 3994101665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443789074 ↔ P 3994101665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 33321764. -/
theorem cell8_meet : iter 18 443789074 = iter 18 3994101665 := by
  decide +kernel
/-- Cell 9 at j = 1504: u = 675 + 1504*1024 = 1540771, B = 887484178, arrivals 152/144. -/
theorem cell9_arrivals :
    iter 152 887484178 = 1 ∧ iter 144 7987357601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 887484178 ↔ P 7987357601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 151, value 2. -/
theorem cell9_meet : iter 151 887484178 = iter 151 7987357601 := by
  decide +kernel
/-- Cell 10 at j = 1504: u = 163 + 1504*2048 = 3080355, B = 1774284562, arrivals 115/218. -/
theorem cell10_arrivals :
    iter 115 1774284562 = 1 ∧ iter 218 15968561057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1774284562 ↔ P 15968561057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1774284562 ≠ iter k 15968561057 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1504: u = 1187 + 1504*4096 = 6161571, B = 3549064978, arrivals 116/227. -/
theorem cell11_arrivals :
    iter 116 3549064978 = 1 ∧ iter 227 31941584801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3549064978 ↔ P 31941584801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3549064978 ≠ iter k 31941584801 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1504: u = 7331 + 1504*8192 = 12328099, B = 7100985106, arrivals 163/131. -/
theorem cell12_arrivals :
    iter 163 7100985106 = 1 ∧ iter 131 63908865953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7100985106 ↔ P 63908865953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 162, value 2. -/
theorem cell12_meet : iter 162 7100985106 = iter 162 63908865953 := by
  decide +kernel
/-- Cell 13 at j = 1504: u = 3235 + 1504*16384 = 24644771, B = 14195388178, arrivals 156/156. -/
theorem cell13_arrivals :
    iter 156 14195388178 = 1 ∧ iter 156 127758493601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14195388178 ↔ P 127758493601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 55, value 9013484. -/
theorem cell13_meet : iter 55 14195388178 = iter 55 127758493601 := by
  decide +kernel
/-- Cell 14 at j = 1504: u = 11427 + 1504*32768 = 49294499, B = 28393631506, arrivals 165/165. -/
theorem cell14_arrivals :
    iter 165 28393631506 = 1 ∧ iter 165 255542683553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28393631506 ↔ P 255542683553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 57, value 1502399. -/
theorem cell14_meet : iter 57 28393631506 = iter 57 255542683553 := by
  decide +kernel
/-- Cell 16 at j = 1504: u = 27811 + 1504*131072 = 197160099, B = 113564217106, arrivals 167/159. -/
theorem cell16_arrivals :
    iter 167 113564217106 = 1 ∧ iter 159 1022077953953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113564217106 ↔ P 1022077953953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 166, value 2. -/
theorem cell16_meet : iter 166 113564217106 = iter 166 1022077953953 := by
  decide +kernel
/-- Cell 17 at j = 1504: u = 224419 + 1504*262144 = 394488995, B = 227225661202, arrivals 122/136. -/
theorem cell17_arrivals :
    iter 122 227225661202 = 1 ∧ iter 136 2045030950817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227225661202 ↔ P 2045030950817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 135, value 2. -/
theorem cell17_meet : iter 135 227225661202 = iter 135 2045030950817 := by
  decide +kernel
/-- Cell 18 at j = 1504: u = 93347 + 1504*524288 = 788622499, B = 454246559506, arrivals 169/169. -/
theorem cell18_arrivals :
    iter 169 454246559506 = 1 ∧ iter 169 4088219035553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454246559506 ↔ P 4088219035553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 50, value 12660752. -/
theorem cell18_meet : iter 50 454246559506 = iter 50 4088219035553 := by
  decide +kernel
/-- Cell 28 at j = 1504: u = 409824419 + 1504*452984832 = 681699011747, B = 392658630766354, arrivals 142/239. -/
theorem cell28_arrivals :
    iter 142 392658630766354 = 1 ∧ iter 239 3533927676897185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392658630766354 ↔ P 3533927676897185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 392658630766354 ≠ iter k 3533927676897185 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1504: [2, 3, 5, 6, 10, 11, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6934546 ≠ iter k 62410913 ∧
    iter k 13867282 ≠ iter k 124805537 ∧
    iter k 55445266 ≠ iter k 499007393 ∧
    iter k 110944018 ≠ iter k 998496161 ∧
    iter k 1774284562 ≠ iter k 15968561057 ∧
    iter k 3549064978 ≠ iter k 31941584801 ∧
    iter k 392658630766354 ≠ iter k 3533927676897185 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1504

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2640.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2640, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2640 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2640.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2640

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










/-- Cell 0 at j = 2640: u = 0 + 2640*2 = 5280, B = 3041362, arrivals 58/109. -/
theorem cell0_arrivals :
    iter 58 3041362 = 1 ∧ iter 109 27372257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3041362 ↔ P 27372257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3041362 ≠ iter k 27372257 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2640: u = 1 + 2640*4 = 10561, B = 6083218, arrivals 59/64. -/
theorem cell1_arrivals :
    iter 59 6083218 = 1 ∧ iter 64 54748961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6083218 ↔ P 54748961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6083218 ≠ iter k 54748961 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2640: u = 7 + 2640*8 = 21127, B = 12169234, arrivals 114/114. -/
theorem cell2_arrivals :
    iter 114 12169234 = 1 ∧ iter 114 109523105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12169234 ↔ P 109523105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 76, value 17624. -/
theorem cell2_meet : iter 76 12169234 = iter 76 109523105 := by
  decide +kernel
/-- Cell 3 at j = 2640: u = 11 + 2640*16 = 42251, B = 24336658, arrivals 115/161. -/
theorem cell3_arrivals :
    iter 115 24336658 = 1 ∧ iter 161 219029921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24336658 ↔ P 219029921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 160, value 2. -/
theorem cell3_meet : iter 160 24336658 = iter 160 219029921 := by
  decide +kernel
/-- Cell 4 at j = 2640: u = 19 + 2640*32 = 84499, B = 48671506, arrivals 151/97. -/
theorem cell4_arrivals :
    iter 151 48671506 = 1 ∧ iter 97 438043553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48671506 ↔ P 438043553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 150, value 2. -/
theorem cell4_meet : iter 150 48671506 = iter 150 438043553 := by
  decide +kernel
/-- Cell 5 at j = 2640: u = 3 + 2640*64 = 168963, B = 97322770, arrivals 152/114. -/
theorem cell5_arrivals :
    iter 152 97322770 = 1 ∧ iter 114 875904929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97322770 ↔ P 875904929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 151, value 2. -/
theorem cell5_meet : iter 151 97322770 = iter 151 875904929 := by
  decide +kernel
/-- Cell 6 at j = 2640: u = 99 + 2640*128 = 338019, B = 194699026, arrivals 153/118. -/
theorem cell6_arrivals :
    iter 153 194699026 = 1 ∧ iter 118 1752291233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194699026 ↔ P 1752291233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 194699026 ≠ iter k 1752291233 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2640: u = 35 + 2640*256 = 675875, B = 389304082, arrivals 154/154. -/
theorem cell7_arrivals :
    iter 154 389304082 = 1 ∧ iter 154 3503736737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389304082 ↔ P 3503736737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 38974367. -/
theorem cell7_meet : iter 16 389304082 = iter 16 3503736737 := by
  decide +kernel
/-- Cell 8 at j = 2640: u = 419 + 2640*512 = 1352099, B = 778809106, arrivals 120/120. -/
theorem cell8_arrivals :
    iter 120 778809106 = 1 ∧ iter 120 7009281953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 778809106 ↔ P 7009281953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 58476638. -/
theorem cell8_meet : iter 18 778809106 = iter 18 7009281953 := by
  decide +kernel
/-- Cell 9 at j = 2640: u = 675 + 2640*1024 = 2704035, B = 1557524242, arrivals 129/148. -/
theorem cell9_arrivals :
    iter 129 1557524242 = 1 ∧ iter 148 14017718177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1557524242 ↔ P 14017718177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1557524242 ≠ iter k 14017718177 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2640: u = 163 + 2640*2048 = 5406883, B = 3114364690, arrivals 68/222. -/
theorem cell10_arrivals :
    iter 68 3114364690 = 1 ∧ iter 222 28029282209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3114364690 ↔ P 28029282209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 221, value 2. -/
theorem cell10_meet : iter 221 3114364690 = iter 221 28029282209 := by
  decide +kernel
/-- Cell 11 at j = 2640: u = 1187 + 2640*4096 = 10814627, B = 6229225234, arrivals 69/150. -/
theorem cell11_arrivals :
    iter 69 6229225234 = 1 ∧ iter 150 56063027105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6229225234 ↔ P 56063027105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6229225234 ≠ iter k 56063027105 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2640: u = 7331 + 2640*8192 = 21634211, B = 12461305618, arrivals 124/327. -/
theorem cell12_arrivals :
    iter 124 12461305618 = 1 ∧ iter 327 112151750561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12461305618 ↔ P 112151750561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12461305618 ≠ iter k 112151750561 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2640: u = 3235 + 2640*16384 = 43256995, B = 24916029202, arrivals 225/171. -/
theorem cell13_arrivals :
    iter 225 24916029202 = 1 ∧ iter 171 224244262817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24916029202 ↔ P 224244262817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 224, value 2. -/
theorem cell13_meet : iter 224 24916029202 = iter 224 224244262817 := by
  decide +kernel
/-- Cell 14 at j = 2640: u = 11427 + 2640*32768 = 86518947, B = 49834913554, arrivals 123/123. -/
theorem cell14_arrivals :
    iter 123 49834913554 = 1 ∧ iter 123 448514221985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49834913554 ↔ P 448514221985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 74, value 1187957. -/
theorem cell14_meet : iter 74 49834913554 = iter 74 448514221985 := by
  decide +kernel
/-- Cell 16 at j = 2640: u = 27811 + 2640*131072 = 346057891, B = 199329345298, arrivals 190/228. -/
theorem cell16_arrivals :
    iter 190 199329345298 = 1 ∧ iter 228 1793964107681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199329345298 ↔ P 1793964107681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 227, value 2. -/
theorem cell16_meet : iter 227 199329345298 = iter 227 1793964107681 := by
  decide +kernel
/-- Cell 17 at j = 2640: u = 224419 + 2640*262144 = 692284579, B = 398755917586, arrivals 110/159. -/
theorem cell17_arrivals :
    iter 110 398755917586 = 1 ∧ iter 159 3588803258273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398755917586 ↔ P 3588803258273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 398755917586 ≠ iter k 3588803258273 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2640: u = 93347 + 2640*524288 = 1384213667, B = 797307072274, arrivals 127/176. -/
theorem cell18_arrivals :
    iter 127 797307072274 = 1 ∧ iter 176 7175763650465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 797307072274 ↔ P 7175763650465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 797307072274 ≠ iter k 7175763650465 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2640: u = 409824419 + 2640*452984832 = 1196289780899, B = 689062913797906, arrivals 235/165. -/
theorem cell28_arrivals :
    iter 235 689062913797906 = 1 ∧ iter 165 6201566224181153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 689062913797906 ↔ P 6201566224181153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 234, value 2. -/
theorem cell28_meet : iter 234 689062913797906 = iter 234 6201566224181153 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2640: [0, 1, 6, 9, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3041362 ≠ iter k 27372257 ∧
    iter k 6083218 ≠ iter k 54748961 ∧
    iter k 194699026 ≠ iter k 1752291233 ∧
    iter k 1557524242 ≠ iter k 14017718177 ∧
    iter k 6229225234 ≠ iter k 56063027105 ∧
    iter k 12461305618 ≠ iter k 112151750561 ∧
    iter k 398755917586 ≠ iter k 3588803258273 ∧
    iter k 797307072274 ≠ iter k 7175763650465 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2640

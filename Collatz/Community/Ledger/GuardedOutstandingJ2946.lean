set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2946.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2946, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2946 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2946.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2946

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










/-- Cell 0 at j = 2946: u = 0 + 2946*2 = 5892, B = 3393874, arrivals 117/163. -/
theorem cell0_arrivals :
    iter 117 3393874 = 1 ∧ iter 163 30544865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3393874 ↔ P 30544865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 3393874 = iter 162 30544865 := by
  decide +kernel
/-- Cell 1 at j = 2946: u = 1 + 2946*4 = 11785, B = 6788242, arrivals 61/118. -/
theorem cell1_arrivals :
    iter 61 6788242 = 1 ∧ iter 118 61094177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6788242 ↔ P 61094177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6788242 ≠ iter k 61094177 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2946: u = 7 + 2946*8 = 23575, B = 13579282, arrivals 165/146. -/
theorem cell2_arrivals :
    iter 165 13579282 = 1 ∧ iter 146 122213537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13579282 ↔ P 122213537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13579282 ≠ iter k 122213537 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2946: u = 11 + 2946*16 = 47147, B = 27156754, arrivals 93/93. -/
theorem cell3_arrivals :
    iter 93 27156754 = 1 ∧ iter 93 244410785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27156754 ↔ P 244410785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 25, value 1290341. -/
theorem cell3_meet : iter 25 27156754 = iter 25 244410785 := by
  decide +kernel
/-- Cell 4 at j = 2946: u = 19 + 2946*32 = 94291, B = 54311698, arrivals 148/148. -/
theorem cell4_arrivals :
    iter 148 54311698 = 1 ∧ iter 148 488805281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54311698 ↔ P 488805281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 38. -/
theorem cell4_meet : iter 133 54311698 = iter 133 488805281 := by
  decide +kernel
/-- Cell 5 at j = 2946: u = 3 + 2946*64 = 188547, B = 108603154, arrivals 79/103. -/
theorem cell5_arrivals :
    iter 79 108603154 = 1 ∧ iter 103 977428385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108603154 ↔ P 977428385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 102, value 2. -/
theorem cell5_meet : iter 102 108603154 = iter 102 977428385 := by
  decide +kernel
/-- Cell 6 at j = 2946: u = 99 + 2946*128 = 377187, B = 217259794, arrivals 253/169. -/
theorem cell6_arrivals :
    iter 253 217259794 = 1 ∧ iter 169 1955338145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217259794 ↔ P 1955338145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 252, value 2. -/
theorem cell6_meet : iter 252 217259794 = iter 252 1955338145 := by
  decide +kernel
/-- Cell 7 at j = 2946: u = 35 + 2946*256 = 754211, B = 434425618, arrivals 116/97. -/
theorem cell7_arrivals :
    iter 116 434425618 = 1 ∧ iter 97 3909830561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434425618 ↔ P 3909830561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 434425618 ≠ iter k 3909830561 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2946: u = 419 + 2946*512 = 1508771, B = 869052178, arrivals 114/152. -/
theorem cell8_arrivals :
    iter 114 869052178 = 1 ∧ iter 152 7821469601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 869052178 ↔ P 7821469601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 151, value 2. -/
theorem cell8_meet : iter 151 869052178 = iter 151 7821469601 := by
  decide +kernel
/-- Cell 9 at j = 2946: u = 675 + 2946*1024 = 3017379, B = 1738010386, arrivals 191/153. -/
theorem cell9_arrivals :
    iter 191 1738010386 = 1 ∧ iter 153 15642093473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1738010386 ↔ P 15642093473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 190, value 2. -/
theorem cell9_meet : iter 190 1738010386 = iter 190 15642093473 := by
  decide +kernel
/-- Cell 10 at j = 2946: u = 163 + 2946*2048 = 6033571, B = 3475336978, arrivals 84/154. -/
theorem cell10_arrivals :
    iter 84 3475336978 = 1 ∧ iter 154 31278032801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3475336978 ↔ P 31278032801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 153, value 2. -/
theorem cell10_meet : iter 153 3475336978 = iter 153 31278032801 := by
  decide +kernel
/-- Cell 11 at j = 2946: u = 1187 + 2946*4096 = 12068003, B = 6951169810, arrivals 155/155. -/
theorem cell11_arrivals :
    iter 155 6951169810 = 1 ∧ iter 155 62560528289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6951169810 ↔ P 62560528289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 67, value 87284. -/
theorem cell11_meet : iter 67 6951169810 = iter 67 62560528289 := by
  decide +kernel
/-- Cell 12 at j = 2946: u = 7331 + 2946*8192 = 24140963, B = 13905194770, arrivals 118/183. -/
theorem cell12_arrivals :
    iter 118 13905194770 = 1 ∧ iter 183 125146752929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13905194770 ↔ P 125146752929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13905194770 ≠ iter k 125146752929 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2946: u = 3235 + 2946*16384 = 48270499, B = 27803807506, arrivals 222/184. -/
theorem cell13_arrivals :
    iter 222 27803807506 = 1 ∧ iter 184 250234267553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27803807506 ↔ P 250234267553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 221, value 2. -/
theorem cell13_meet : iter 221 27803807506 = iter 221 250234267553 := by
  decide +kernel
/-- Cell 14 at j = 2946: u = 11427 + 2946*32768 = 96545955, B = 55610470162, arrivals 88/158. -/
theorem cell14_arrivals :
    iter 88 55610470162 = 1 ∧ iter 158 500494231457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55610470162 ↔ P 500494231457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 157, value 2. -/
theorem cell14_meet : iter 157 55610470162 = iter 157 500494231457 := by
  decide +kernel
/-- Cell 16 at j = 2946: u = 27811 + 2946*131072 = 386165923, B = 222431571730, arrivals 90/90. -/
theorem cell16_arrivals :
    iter 90 222431571730 = 1 ∧ iter 90 2001884145569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222431571730 ↔ P 2001884145569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 330272849. -/
theorem cell16_meet : iter 30 222431571730 = iter 30 2001884145569 := by
  decide +kernel
/-- Cell 17 at j = 2946: u = 224419 + 2946*262144 = 772500643, B = 444960370450, arrivals 264/199. -/
theorem cell17_arrivals :
    iter 264 444960370450 = 1 ∧ iter 199 4004643334049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444960370450 ↔ P 4004643334049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 444960370450 ≠ iter k 4004643334049 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2946: u = 93347 + 2946*524288 = 1544645795, B = 889715978002, arrivals 200/330. -/
theorem cell18_arrivals :
    iter 200 889715978002 = 1 ∧ iter 330 8007443802017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 889715978002 ↔ P 8007443802017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 329, value 2. -/
theorem cell18_meet : iter 329 889715978002 = iter 329 8007443802017 := by
  decide +kernel
/-- Cell 28 at j = 2946: u = 409824419 + 2946*452984832 = 1334903139491, B = 768904208346898, arrivals 194/194. -/
theorem cell28_arrivals :
    iter 194 768904208346898 = 1 ∧ iter 194 6920137875122081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 768904208346898 ↔ P 6920137875122081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 152397387839. -/
theorem cell28_meet : iter 44 768904208346898 = iter 44 6920137875122081 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2946: [1, 2, 7, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6788242 ≠ iter k 61094177 ∧
    iter k 13579282 ≠ iter k 122213537 ∧
    iter k 434425618 ≠ iter k 3909830561 ∧
    iter k 13905194770 ≠ iter k 125146752929 ∧
    iter k 444960370450 ≠ iter k 4004643334049 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell7_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2946

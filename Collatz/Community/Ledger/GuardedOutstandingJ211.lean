set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 211.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 211, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 211 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 211.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ211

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










/-- Cell 0 at j = 211: u = 0 + 211*2 = 422, B = 243154, arrivals 118/110. -/
theorem cell0_arrivals :
    iter 118 243154 = 1 ∧ iter 110 2188385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243154 ↔ P 2188385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 117, value 2. -/
theorem cell0_meet : iter 117 243154 = iter 117 2188385 := by
  decide +kernel
/-- Cell 1 at j = 211: u = 1 + 211*4 = 845, B = 486802, arrivals 62/62. -/
theorem cell1_arrivals :
    iter 62 486802 = 1 ∧ iter 62 4381217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486802 ↔ P 4381217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 32, value 4880. -/
theorem cell1_meet : iter 32 486802 = iter 32 4381217 := by
  decide +kernel
/-- Cell 2 at j = 211: u = 7 + 211*8 = 1695, B = 976402, arrivals 158/115. -/
theorem cell2_arrivals :
    iter 158 976402 = 1 ∧ iter 115 8787617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 976402 ↔ P 8787617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 976402 ≠ iter k 8787617 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 211: u = 11 + 211*16 = 3387, B = 1950994, arrivals 67/113. -/
theorem cell3_arrivals :
    iter 67 1950994 = 1 ∧ iter 113 17558945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1950994 ↔ P 17558945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 112, value 2. -/
theorem cell3_meet : iter 112 1950994 = iter 112 17558945 := by
  decide +kernel
/-- Cell 4 at j = 211: u = 19 + 211*32 = 6771, B = 3900178, arrivals 117/84. -/
theorem cell4_arrivals :
    iter 117 3900178 = 1 ∧ iter 84 35101601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3900178 ↔ P 35101601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 3900178 ≠ iter k 35101601 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 211: u = 3 + 211*64 = 13507, B = 7780114, arrivals 161/161. -/
theorem cell5_arrivals :
    iter 161 7780114 = 1 ∧ iter 161 70021025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7780114 ↔ P 70021025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 52, value 39521. -/
theorem cell5_meet : iter 52 7780114 = iter 52 70021025 := by
  decide +kernel
/-- Cell 6 at j = 211: u = 99 + 211*128 = 27107, B = 15613714, arrivals 208/151. -/
theorem cell6_arrivals :
    iter 208 15613714 = 1 ∧ iter 151 140523425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15613714 ↔ P 140523425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 15613714 ≠ iter k 140523425 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 211: u = 35 + 211*256 = 54051, B = 31133458, arrivals 136/136. -/
theorem cell7_arrivals :
    iter 136 31133458 = 1 ∧ iter 136 280201121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31133458 ↔ P 280201121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 10519409. -/
theorem cell7_meet : iter 19 31133458 = iter 19 280201121 := by
  decide +kernel
/-- Cell 8 at j = 211: u = 419 + 211*512 = 108451, B = 62467858, arrivals 91/153. -/
theorem cell8_arrivals :
    iter 91 62467858 = 1 ∧ iter 153 562210721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62467858 ↔ P 562210721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 152, value 2. -/
theorem cell8_meet : iter 152 62467858 = iter 152 562210721 := by
  decide +kernel
/-- Cell 9 at j = 211: u = 675 + 211*1024 = 216739, B = 124841746, arrivals 146/146. -/
theorem cell9_arrivals :
    iter 146 124841746 = 1 ∧ iter 146 1123575713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124841746 ↔ P 1123575713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 36, value 78203. -/
theorem cell9_meet : iter 36 124841746 = iter 36 1123575713 := by
  decide +kernel
/-- Cell 10 at j = 211: u = 163 + 211*2048 = 432291, B = 248999698, arrivals 74/128. -/
theorem cell10_arrivals :
    iter 74 248999698 = 1 ∧ iter 128 2240997281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248999698 ↔ P 2240997281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 127, value 2. -/
theorem cell10_meet : iter 127 248999698 = iter 127 2240997281 := by
  decide +kernel
/-- Cell 11 at j = 211: u = 1187 + 211*4096 = 865443, B = 498495250, arrivals 140/110. -/
theorem cell11_arrivals :
    iter 140 498495250 = 1 ∧ iter 110 4486457249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498495250 ↔ P 4486457249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 139, value 2. -/
theorem cell11_meet : iter 139 498495250 = iter 139 4486457249 := by
  decide +kernel
/-- Cell 12 at j = 211: u = 7331 + 211*8192 = 1735843, B = 999845650, arrivals 141/206. -/
theorem cell12_arrivals :
    iter 141 999845650 = 1 ∧ iter 206 8998610849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 999845650 ↔ P 8998610849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 999845650 ≠ iter k 8998610849 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 211: u = 3235 + 211*16384 = 3460259, B = 1993109266, arrivals 215/142. -/
theorem cell13_arrivals :
    iter 215 1993109266 = 1 ∧ iter 142 17937983393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1993109266 ↔ P 17937983393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1993109266 ≠ iter k 17937983393 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 211: u = 11427 + 211*32768 = 6925475, B = 3989073682, arrivals 78/116. -/
theorem cell14_arrivals :
    iter 78 3989073682 = 1 ∧ iter 116 35901663137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3989073682 ↔ P 35901663137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 115, value 2. -/
theorem cell14_meet : iter 115 3989073682 = iter 115 35901663137 := by
  decide +kernel
/-- Cell 16 at j = 211: u = 27811 + 211*131072 = 27684003, B = 15945985810, arrivals 218/218. -/
theorem cell16_arrivals :
    iter 218 15945985810 = 1 ∧ iter 218 143513872289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15945985810 ↔ P 143513872289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 71031188. -/
theorem cell16_meet : iter 30 15945985810 = iter 30 143513872289 := by
  decide +kernel
/-- Cell 17 at j = 211: u = 224419 + 211*262144 = 55536803, B = 31989198610, arrivals 173/173. -/
theorem cell17_arrivals :
    iter 173 31989198610 = 1 ∧ iter 173 287902787489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31989198610 ↔ P 287902787489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 55, value 2256869. -/
theorem cell17_meet : iter 55 31989198610 = iter 55 287902787489 := by
  decide +kernel
/-- Cell 18 at j = 211: u = 93347 + 211*524288 = 110718115, B = 63773634322, arrivals 128/220. -/
theorem cell18_arrivals :
    iter 128 63773634322 = 1 ∧ iter 220 573962708897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63773634322 ↔ P 573962708897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 219, value 2. -/
theorem cell18_meet : iter 219 63773634322 = iter 219 573962708897 := by
  decide +kernel
/-- Cell 28 at j = 211: u = 409824419 + 211*452984832 = 95989623971, B = 55290023407378, arrivals 152/263. -/
theorem cell28_arrivals :
    iter 152 55290023407378 = 1 ∧ iter 263 497610210666401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55290023407378 ↔ P 497610210666401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 55290023407378 ≠ iter k 497610210666401 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 211: [2, 4, 6, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 976402 ≠ iter k 8787617 ∧
    iter k 3900178 ≠ iter k 35101601 ∧
    iter k 15613714 ≠ iter k 140523425 ∧
    iter k 999845650 ≠ iter k 8998610849 ∧
    iter k 1993109266 ≠ iter k 17937983393 ∧
    iter k 55290023407378 ≠ iter k 497610210666401 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ211

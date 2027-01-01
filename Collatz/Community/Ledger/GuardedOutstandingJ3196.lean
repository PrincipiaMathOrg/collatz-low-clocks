set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3196.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3196, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3196 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3196.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3196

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










/-- Cell 0 at j = 3196: u = 0 + 3196*2 = 6392, B = 3681874, arrivals 198/198. -/
theorem cell0_arrivals :
    iter 198 3681874 = 1 ∧ iter 198 33136865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3681874 ↔ P 33136865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 102, value 3422. -/
theorem cell0_meet : iter 102 3681874 = iter 102 33136865 := by
  decide +kernel
/-- Cell 1 at j = 3196: u = 1 + 3196*4 = 12785, B = 7364242, arrivals 126/126. -/
theorem cell1_arrivals :
    iter 126 7364242 = 1 ∧ iter 126 66278177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7364242 ↔ P 66278177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 80, value 668. -/
theorem cell1_meet : iter 80 7364242 = iter 80 66278177 := by
  decide +kernel
/-- Cell 2 at j = 3196: u = 7 + 3196*8 = 25575, B = 14731282, arrivals 173/173. -/
theorem cell2_arrivals :
    iter 173 14731282 = 1 ∧ iter 173 132581537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14731282 ↔ P 132581537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 80, value 1334. -/
theorem cell2_meet : iter 80 14731282 = iter 80 132581537 := by
  decide +kernel
/-- Cell 3 at j = 3196: u = 11 + 3196*16 = 51147, B = 29460754, arrivals 174/201. -/
theorem cell3_arrivals :
    iter 174 29460754 = 1 ∧ iter 201 265146785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29460754 ↔ P 265146785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29460754 ≠ iter k 265146785 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3196: u = 19 + 3196*32 = 102291, B = 58919698, arrivals 148/148. -/
theorem cell4_arrivals :
    iter 148 58919698 = 1 ∧ iter 148 530277281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58919698 ↔ P 530277281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 31, value 10629512. -/
theorem cell4_meet : iter 31 58919698 = iter 31 530277281 := by
  decide +kernel
/-- Cell 5 at j = 3196: u = 3 + 3196*64 = 204547, B = 117819154, arrivals 130/184. -/
theorem cell5_arrivals :
    iter 130 117819154 = 1 ∧ iter 184 1060372385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117819154 ↔ P 1060372385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 183, value 2. -/
theorem cell5_meet : iter 183 117819154 = iter 183 1060372385 := by
  decide +kernel
/-- Cell 6 at j = 3196: u = 99 + 3196*128 = 409187, B = 235691794, arrivals 101/101. -/
theorem cell6_arrivals :
    iter 101 235691794 = 1 ∧ iter 101 2121226145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235691794 ↔ P 2121226145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 37, value 664382. -/
theorem cell6_meet : iter 37 235691794 = iter 37 2121226145 := by
  decide +kernel
/-- Cell 7 at j = 3196: u = 35 + 3196*256 = 818211, B = 471289618, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 471289618 = 1 ∧ iter 132 4241606561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471289618 ↔ P 4241606561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 47182178. -/
theorem cell7_meet : iter 16 471289618 = iter 16 4241606561 := by
  decide +kernel
/-- Cell 8 at j = 3196: u = 419 + 3196*512 = 1636771, B = 942780178, arrivals 179/114. -/
theorem cell8_arrivals :
    iter 179 942780178 = 1 ∧ iter 114 8485021601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 942780178 ↔ P 8485021601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 942780178 ≠ iter k 8485021601 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3196: u = 675 + 3196*1024 = 3273379, B = 1885466386, arrivals 207/188. -/
theorem cell9_arrivals :
    iter 207 1885466386 = 1 ∧ iter 188 16969197473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1885466386 ↔ P 16969197473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1885466386 ≠ iter k 16969197473 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3196: u = 163 + 3196*2048 = 6545571, B = 3770248978, arrivals 78/105. -/
theorem cell10_arrivals :
    iter 78 3770248978 = 1 ∧ iter 105 33932240801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3770248978 ↔ P 33932240801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3770248978 ≠ iter k 33932240801 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3196: u = 1187 + 3196*4096 = 13092003, B = 7540993810, arrivals 152/106. -/
theorem cell11_arrivals :
    iter 152 7540993810 = 1 ∧ iter 106 67868944289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7540993810 ↔ P 67868944289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 151, value 2. -/
theorem cell11_meet : iter 151 7540993810 = iter 151 67868944289 := by
  decide +kernel
/-- Cell 12 at j = 3196: u = 7331 + 3196*8192 = 26188963, B = 15084842770, arrivals 183/164. -/
theorem cell12_arrivals :
    iter 183 15084842770 = 1 ∧ iter 164 135763584929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15084842770 ↔ P 135763584929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15084842770 ≠ iter k 135763584929 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3196: u = 3235 + 3196*16384 = 52366499, B = 30163103506, arrivals 287/211. -/
theorem cell13_arrivals :
    iter 287 30163103506 = 1 ∧ iter 211 271467931553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30163103506 ↔ P 271467931553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 286, value 2. -/
theorem cell13_meet : iter 286 30163103506 = iter 286 271467931553 := by
  decide +kernel
/-- Cell 14 at j = 3196: u = 11427 + 3196*32768 = 104737955, B = 60329062162, arrivals 185/139. -/
theorem cell14_arrivals :
    iter 185 60329062162 = 1 ∧ iter 139 542961559457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60329062162 ↔ P 542961559457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 184, value 2. -/
theorem cell14_meet : iter 184 60329062162 = iter 184 542961559457 := by
  decide +kernel
/-- Cell 16 at j = 3196: u = 27811 + 3196*131072 = 418933923, B = 241305939730, arrivals 233/141. -/
theorem cell16_arrivals :
    iter 233 241305939730 = 1 ∧ iter 141 2171753457569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241305939730 ↔ P 2171753457569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 232, value 2. -/
theorem cell16_meet : iter 232 241305939730 = iter 232 2171753457569 := by
  decide +kernel
/-- Cell 17 at j = 3196: u = 224419 + 3196*262144 = 838036643, B = 482709106450, arrivals 169/210. -/
theorem cell17_arrivals :
    iter 169 482709106450 = 1 ∧ iter 210 4344381958049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482709106450 ↔ P 4344381958049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 482709106450 ≠ iter k 4344381958049 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3196: u = 93347 + 3196*524288 = 1675717795, B = 965213450002, arrivals 143/235. -/
theorem cell18_arrivals :
    iter 143 965213450002 = 1 ∧ iter 235 8686921050017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 965213450002 ↔ P 8686921050017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 234, value 2. -/
theorem cell18_meet : iter 234 965213450002 = iter 234 8686921050017 := by
  decide +kernel
/-- Cell 28 at j = 3196: u = 409824419 + 3196*452984832 = 1448149347491, B = 834134024154898, arrivals 216/216. -/
theorem cell28_arrivals :
    iter 216 834134024154898 = 1 ∧ iter 216 7507206217394081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 834134024154898 ↔ P 7507206217394081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 94, value 10077614129. -/
theorem cell28_meet : iter 94 834134024154898 = iter 94 7507206217394081 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3196: [3, 8, 9, 10, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 29460754 ≠ iter k 265146785 ∧
    iter k 942780178 ≠ iter k 8485021601 ∧
    iter k 1885466386 ≠ iter k 16969197473 ∧
    iter k 3770248978 ≠ iter k 33932240801 ∧
    iter k 15084842770 ≠ iter k 135763584929 ∧
    iter k 482709106450 ≠ iter k 4344381958049 :=
  ⟨cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3196

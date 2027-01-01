set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2690.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2690, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2690 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2690.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2690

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










/-- Cell 0 at j = 2690: u = 0 + 2690*2 = 5380, B = 3098962, arrivals 136/128. -/
theorem cell0_arrivals :
    iter 136 3098962 = 1 ∧ iter 128 27890657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3098962 ↔ P 27890657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 135, value 2. -/
theorem cell0_meet : iter 135 3098962 = iter 135 27890657 := by
  decide +kernel
/-- Cell 1 at j = 2690: u = 1 + 2690*4 = 10761, B = 6198418, arrivals 251/251. -/
theorem cell1_arrivals :
    iter 251 6198418 = 1 ∧ iter 251 55785761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6198418 ↔ P 55785761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 13418885. -/
theorem cell1_meet : iter 29 6198418 = iter 29 55785761 := by
  decide +kernel
/-- Cell 2 at j = 2690: u = 7 + 2690*8 = 21527, B = 12399634, arrivals 111/176. -/
theorem cell2_arrivals :
    iter 111 12399634 = 1 ∧ iter 176 111596705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12399634 ↔ P 111596705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12399634 ≠ iter k 111596705 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2690: u = 11 + 2690*16 = 43051, B = 24797458, arrivals 66/131. -/
theorem cell3_arrivals :
    iter 66 24797458 = 1 ∧ iter 131 223177121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24797458 ↔ P 223177121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24797458 ≠ iter k 223177121 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2690: u = 19 + 2690*32 = 86099, B = 49593106, arrivals 113/208. -/
theorem cell4_arrivals :
    iter 113 49593106 = 1 ∧ iter 208 446337953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49593106 ↔ P 446337953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 49593106 ≠ iter k 446337953 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2690: u = 3 + 2690*64 = 172163, B = 99165970, arrivals 190/141. -/
theorem cell5_arrivals :
    iter 190 99165970 = 1 ∧ iter 141 892493729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99165970 ↔ P 892493729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 99165970 ≠ iter k 892493729 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2690: u = 99 + 2690*128 = 344419, B = 198385426, arrivals 153/80. -/
theorem cell6_arrivals :
    iter 153 198385426 = 1 ∧ iter 80 1785468833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198385426 ↔ P 1785468833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 198385426 ≠ iter k 1785468833 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2690: u = 35 + 2690*256 = 688675, B = 396676882, arrivals 116/108. -/
theorem cell7_arrivals :
    iter 116 396676882 = 1 ∧ iter 108 3570091937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396676882 ↔ P 3570091937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 115, value 2. -/
theorem cell7_meet : iter 115 396676882 = iter 115 3570091937 := by
  decide +kernel
/-- Cell 8 at j = 2690: u = 419 + 2690*512 = 1377699, B = 793554706, arrivals 136/136. -/
theorem cell8_arrivals :
    iter 136 793554706 = 1 ∧ iter 136 7141992353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 793554706 ↔ P 7141992353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 41, value 11324387. -/
theorem cell8_meet : iter 41 793554706 = iter 41 7141992353 := by
  decide +kernel
/-- Cell 9 at j = 2690: u = 675 + 2690*1024 = 2755235, B = 1587015442, arrivals 118/286. -/
theorem cell9_arrivals :
    iter 118 1587015442 = 1 ∧ iter 286 14283138977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1587015442 ↔ P 14283138977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 285, value 2. -/
theorem cell9_meet : iter 285 1587015442 = iter 285 14283138977 := by
  decide +kernel
/-- Cell 10 at j = 2690: u = 163 + 2690*2048 = 5509283, B = 3173347090, arrivals 81/195. -/
theorem cell10_arrivals :
    iter 81 3173347090 = 1 ∧ iter 195 28560123809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3173347090 ↔ P 28560123809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 194, value 2. -/
theorem cell10_meet : iter 194 3173347090 = iter 194 28560123809 := by
  decide +kernel
/-- Cell 11 at j = 2690: u = 1187 + 2690*4096 = 11019427, B = 6347190034, arrivals 139/120. -/
theorem cell11_arrivals :
    iter 139 6347190034 = 1 ∧ iter 120 57124710305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6347190034 ↔ P 57124710305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6347190034 ≠ iter k 57124710305 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2690: u = 7331 + 2690*8192 = 22043811, B = 12697235218, arrivals 186/140. -/
theorem cell12_arrivals :
    iter 186 12697235218 = 1 ∧ iter 140 114275116961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12697235218 ↔ P 114275116961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 185, value 2. -/
theorem cell12_meet : iter 185 12697235218 = iter 185 114275116961 := by
  decide +kernel
/-- Cell 13 at j = 2690: u = 3235 + 2690*16384 = 44076195, B = 25387888402, arrivals 236/198. -/
theorem cell13_arrivals :
    iter 236 25387888402 = 1 ∧ iter 198 228490995617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25387888402 ↔ P 228490995617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 235, value 2. -/
theorem cell13_meet : iter 235 25387888402 = iter 235 228490995617 := by
  decide +kernel
/-- Cell 14 at j = 2690: u = 11427 + 2690*32768 = 88157347, B = 50778631954, arrivals 123/123. -/
theorem cell14_arrivals :
    iter 123 50778631954 = 1 ∧ iter 123 457007687585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50778631954 ↔ P 457007687585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 90, value 13466. -/
theorem cell14_meet : iter 90 50778631954 = iter 90 457007687585 := by
  decide +kernel
/-- Cell 16 at j = 2690: u = 27811 + 2690*131072 = 352611491, B = 203104218898, arrivals 190/190. -/
theorem cell16_arrivals :
    iter 190 203104218898 = 1 ∧ iter 190 1827937970081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203104218898 ↔ P 1827937970081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 301575035. -/
theorem cell16_meet : iter 30 203104218898 = iter 30 1827937970081 := by
  decide +kernel
/-- Cell 17 at j = 2690: u = 224419 + 2690*262144 = 705391779, B = 406305664786, arrivals 91/153. -/
theorem cell17_arrivals :
    iter 91 406305664786 = 1 ∧ iter 153 3656750983073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406305664786 ↔ P 3656750983073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 152, value 2. -/
theorem cell17_meet : iter 152 406305664786 = iter 152 3656750983073 := by
  decide +kernel
/-- Cell 18 at j = 2690: u = 93347 + 2690*524288 = 1410428067, B = 812406566674, arrivals 230/203. -/
theorem cell18_arrivals :
    iter 230 812406566674 = 1 ∧ iter 203 7311659100065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 812406566674 ↔ P 7311659100065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 812406566674 ≠ iter k 7311659100065 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2690: u = 409824419 + 2690*452984832 = 1218939022499, B = 702108876959506, arrivals 235/235. -/
theorem cell28_arrivals :
    iter 235 702108876959506 = 1 ∧ iter 235 6318979892635553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 702108876959506 ↔ P 6318979892635553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 123696447392. -/
theorem cell28_meet : iter 41 702108876959506 = iter 41 6318979892635553 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2690: [2, 3, 4, 5, 6, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12399634 ≠ iter k 111596705 ∧
    iter k 24797458 ≠ iter k 223177121 ∧
    iter k 49593106 ≠ iter k 446337953 ∧
    iter k 99165970 ≠ iter k 892493729 ∧
    iter k 198385426 ≠ iter k 1785468833 ∧
    iter k 6347190034 ≠ iter k 57124710305 ∧
    iter k 812406566674 ≠ iter k 7311659100065 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2690

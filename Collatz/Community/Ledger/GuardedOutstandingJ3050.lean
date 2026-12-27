set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3050.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3050, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3050 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3050.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3050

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










/-- Cell 0 at j = 3050: u = 0 + 3050*2 = 6100, B = 3513682, arrivals 133/163. -/
theorem cell0_arrivals :
    iter 133 3513682 = 1 ∧ iter 163 31623137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3513682 ↔ P 31623137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 3513682 = iter 162 31623137 := by
  decide +kernel
/-- Cell 1 at j = 3050: u = 1 + 3050*4 = 12201, B = 7027858, arrivals 118/118. -/
theorem cell1_arrivals :
    iter 118 7027858 = 1 ∧ iter 118 63250721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7027858 ↔ P 63250721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 89, value 911. -/
theorem cell1_meet : iter 89 7027858 = iter 89 63250721 := by
  decide +kernel
/-- Cell 2 at j = 3050: u = 7 + 3050*8 = 24407, B = 14058514, arrivals 135/135. -/
theorem cell2_arrivals :
    iter 135 14058514 = 1 ∧ iter 135 126526625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14058514 ↔ P 126526625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 83, value 4295. -/
theorem cell2_meet : iter 83 14058514 = iter 83 126526625 := by
  decide +kernel
/-- Cell 3 at j = 3050: u = 11 + 3050*16 = 48811, B = 28115218, arrivals 104/109. -/
theorem cell3_arrivals :
    iter 104 28115218 = 1 ∧ iter 109 253036961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28115218 ↔ P 253036961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28115218 ≠ iter k 253036961 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3050: u = 19 + 3050*32 = 97619, B = 56228626, arrivals 129/105. -/
theorem cell4_arrivals :
    iter 129 56228626 = 1 ∧ iter 105 506057633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56228626 ↔ P 506057633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 128, value 2. -/
theorem cell4_meet : iter 128 56228626 = iter 128 506057633 := by
  decide +kernel
/-- Cell 5 at j = 3050: u = 3 + 3050*64 = 195203, B = 112437010, arrivals 149/106. -/
theorem cell5_arrivals :
    iter 149 112437010 = 1 ∧ iter 106 1011933089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112437010 ↔ P 1011933089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 112437010 ≠ iter k 1011933089 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3050: u = 99 + 3050*128 = 390499, B = 224927506, arrivals 107/139. -/
theorem cell6_arrivals :
    iter 107 224927506 = 1 ∧ iter 139 2024347553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224927506 ↔ P 2024347553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 224927506 = iter 138 2024347553 := by
  decide +kernel
/-- Cell 7 at j = 3050: u = 35 + 3050*256 = 780835, B = 449761042, arrivals 216/132. -/
theorem cell7_arrivals :
    iter 216 449761042 = 1 ∧ iter 132 4047849377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449761042 ↔ P 4047849377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 215, value 2. -/
theorem cell7_meet : iter 215 449761042 = iter 215 4047849377 := by
  decide +kernel
/-- Cell 8 at j = 3050: u = 419 + 3050*512 = 1562019, B = 899723026, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 899723026 = 1 ∧ iter 114 8097507233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 899723026 ↔ P 8097507233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 227999549. -/
theorem cell8_meet : iter 21 899723026 = iter 21 8097507233 := by
  decide +kernel
/-- Cell 9 at j = 3050: u = 675 + 3050*1024 = 3123875, B = 1799352082, arrivals 96/96. -/
theorem cell9_arrivals :
    iter 96 1799352082 = 1 ∧ iter 96 16194168737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1799352082 ↔ P 16194168737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 24045572. -/
theorem cell9_meet : iter 30 1799352082 = iter 30 16194168737 := by
  decide +kernel
/-- Cell 10 at j = 3050: u = 163 + 3050*2048 = 6246563, B = 3598020370, arrivals 135/276. -/
theorem cell10_arrivals :
    iter 135 3598020370 = 1 ∧ iter 276 32382183329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3598020370 ↔ P 32382183329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3598020370 ≠ iter k 32382183329 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3050: u = 1187 + 3050*4096 = 12493987, B = 7196536594, arrivals 201/144. -/
theorem cell11_arrivals :
    iter 201 7196536594 = 1 ∧ iter 144 64768829345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7196536594 ↔ P 64768829345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7196536594 ≠ iter k 64768829345 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3050: u = 7331 + 3050*8192 = 24992931, B = 14395928338, arrivals 221/164. -/
theorem cell12_arrivals :
    iter 221 14395928338 = 1 ∧ iter 164 129563355041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14395928338 ↔ P 129563355041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14395928338 ≠ iter k 129563355041 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3050: u = 3235 + 3050*16384 = 49974435, B = 28785274642, arrivals 100/203. -/
theorem cell13_arrivals :
    iter 100 28785274642 = 1 ∧ iter 203 259067471777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28785274642 ↔ P 259067471777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28785274642 ≠ iter k 259067471777 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3050: u = 11427 + 3050*32768 = 99953827, B = 57573404434, arrivals 115/166. -/
theorem cell14_arrivals :
    iter 115 57573404434 = 1 ∧ iter 166 518160639905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57573404434 ↔ P 518160639905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 57573404434 ≠ iter k 518160639905 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3050: u = 27811 + 3050*131072 = 399797411, B = 230283308818, arrivals 84/225. -/
theorem cell16_arrivals :
    iter 84 230283308818 = 1 ∧ iter 225 2072549779361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230283308818 ↔ P 2072549779361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 230283308818 ≠ iter k 2072549779361 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3050: u = 224419 + 3050*262144 = 799763619, B = 460663844626, arrivals 123/180. -/
theorem cell17_arrivals :
    iter 123 460663844626 = 1 ∧ iter 180 4145974601633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460663844626 ↔ P 4145974601633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 460663844626 ≠ iter k 4145974601633 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3050: u = 93347 + 3050*524288 = 1599171747, B = 921122926354, arrivals 170/254. -/
theorem cell18_arrivals :
    iter 170 921122926354 = 1 ∧ iter 254 8290106337185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 921122926354 ↔ P 8290106337185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 253, value 2. -/
theorem cell18_meet : iter 253 921122926354 = iter 253 8290106337185 := by
  decide +kernel
/-- Cell 28 at j = 3050: u = 409824419 + 3050*452984832 = 1382013562019, B = 796039811723026, arrivals 316/335. -/
theorem cell28_arrivals :
    iter 316 796039811723026 = 1 ∧ iter 335 7164358305507233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 796039811723026 ↔ P 7164358305507233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 796039811723026 ≠ iter k 7164358305507233 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3050: [3, 5, 10, 11, 12, 13, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 28115218 ≠ iter k 253036961 ∧
    iter k 112437010 ≠ iter k 1011933089 ∧
    iter k 3598020370 ≠ iter k 32382183329 ∧
    iter k 7196536594 ≠ iter k 64768829345 ∧
    iter k 14395928338 ≠ iter k 129563355041 ∧
    iter k 28785274642 ≠ iter k 259067471777 ∧
    iter k 57573404434 ≠ iter k 518160639905 ∧
    iter k 230283308818 ≠ iter k 2072549779361 ∧
    iter k 460663844626 ≠ iter k 4145974601633 ∧
    iter k 796039811723026 ≠ iter k 7164358305507233 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3050

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 313.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 313, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 313 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 313.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ313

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










/-- Cell 0 at j = 313: u = 0 + 313*2 = 626, B = 360658, arrivals 79/117. -/
theorem cell0_arrivals :
    iter 79 360658 = 1 ∧ iter 117 3245921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360658 ↔ P 3245921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 116, value 2. -/
theorem cell0_meet : iter 116 360658 = iter 116 3245921 := by
  decide +kernel
/-- Cell 1 at j = 313: u = 1 + 313*4 = 1253, B = 721810, arrivals 48/83. -/
theorem cell1_arrivals :
    iter 48 721810 = 1 ∧ iter 83 6496289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 721810 ↔ P 6496289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 721810 ≠ iter k 6496289 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 313: u = 7 + 313*8 = 2511, B = 1446418, arrivals 49/149. -/
theorem cell2_arrivals :
    iter 49 1446418 = 1 ∧ iter 149 13017761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1446418 ↔ P 13017761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 148, value 2. -/
theorem cell2_meet : iter 148 1446418 = iter 148 13017761 := by
  decide +kernel
/-- Cell 3 at j = 313: u = 11 + 313*16 = 5019, B = 2891026, arrivals 82/177. -/
theorem cell3_arrivals :
    iter 82 2891026 = 1 ∧ iter 177 26019233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2891026 ↔ P 26019233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2891026 ≠ iter k 26019233 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 313: u = 19 + 313*32 = 10035, B = 5780242, arrivals 178/178. -/
theorem cell4_arrivals :
    iter 178 5780242 = 1 ∧ iter 178 52022177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5780242 ↔ P 52022177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 37, value 439931. -/
theorem cell4_meet : iter 37 5780242 = iter 37 52022177 := by
  decide +kernel
/-- Cell 5 at j = 313: u = 3 + 313*64 = 20035, B = 11540242, arrivals 122/160. -/
theorem cell5_arrivals :
    iter 122 11540242 = 1 ∧ iter 160 103862177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11540242 ↔ P 103862177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 159, value 2. -/
theorem cell5_meet : iter 159 11540242 = iter 159 103862177 := by
  decide +kernel
/-- Cell 6 at j = 313: u = 99 + 313*128 = 40163, B = 23133970, arrivals 161/161. -/
theorem cell6_arrivals :
    iter 161 23133970 = 1 ∧ iter 161 208205729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23133970 ↔ P 208205729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 2605511. -/
theorem cell6_meet : iter 19 23133970 = iter 19 208205729 := by
  decide +kernel
/-- Cell 7 at j = 313: u = 35 + 313*256 = 80163, B = 46173970, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 46173970 = 1 ∧ iter 105 415565729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46173970 ↔ P 415565729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 6933917. -/
theorem cell7_meet : iter 17 46173970 = iter 17 415565729 := by
  decide +kernel
/-- Cell 8 at j = 313: u = 419 + 313*512 = 160675, B = 92548882, arrivals 144/117. -/
theorem cell8_arrivals :
    iter 144 92548882 = 1 ∧ iter 117 832939937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92548882 ↔ P 832939937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 92548882 ≠ iter k 832939937 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 313: u = 675 + 313*1024 = 321187, B = 185003794, arrivals 107/80. -/
theorem cell9_arrivals :
    iter 107 185003794 = 1 ∧ iter 80 1665034145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185003794 ↔ P 1665034145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 185003794 ≠ iter k 1665034145 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 313: u = 163 + 313*2048 = 641187, B = 369323794, arrivals 165/127. -/
theorem cell10_arrivals :
    iter 165 369323794 = 1 ∧ iter 127 3323914145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369323794 ↔ P 3323914145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 369323794 = iter 164 3323914145 := by
  decide +kernel
/-- Cell 11 at j = 313: u = 1187 + 313*4096 = 1283235, B = 739143442, arrivals 93/120. -/
theorem cell11_arrivals :
    iter 93 739143442 = 1 ∧ iter 120 6652290977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 739143442 ↔ P 6652290977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 739143442 ≠ iter k 6652290977 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 313: u = 7331 + 313*8192 = 2571427, B = 1481142034, arrivals 129/156. -/
theorem cell12_arrivals :
    iter 129 1481142034 = 1 ∧ iter 156 13330278305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1481142034 ↔ P 13330278305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1481142034 ≠ iter k 13330278305 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 313: u = 3235 + 313*16384 = 5131427, B = 2955702034, arrivals 160/130. -/
theorem cell13_arrivals :
    iter 160 2955702034 = 1 ∧ iter 130 26601318305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2955702034 ↔ P 26601318305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 159, value 2. -/
theorem cell13_meet : iter 159 2955702034 = iter 159 26601318305 := by
  decide +kernel
/-- Cell 14 at j = 313: u = 11427 + 313*32768 = 10267811, B = 5914259218, arrivals 131/115. -/
theorem cell14_arrivals :
    iter 131 5914259218 = 1 ∧ iter 115 53228332961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5914259218 ↔ P 53228332961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 130, value 2. -/
theorem cell14_meet : iter 130 5914259218 = iter 130 53228332961 := by
  decide +kernel
/-- Cell 16 at j = 313: u = 27811 + 313*131072 = 41053347, B = 23646727954, arrivals 163/236. -/
theorem cell16_arrivals :
    iter 163 23646727954 = 1 ∧ iter 236 212820551585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23646727954 ↔ P 212820551585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 23646727954 ≠ iter k 212820551585 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 313: u = 224419 + 313*262144 = 82275491, B = 47390682898, arrivals 180/180. -/
theorem cell17_arrivals :
    iter 180 47390682898 = 1 ∧ iter 180 426516146081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47390682898 ↔ P 426516146081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 60, value 940349. -/
theorem cell17_meet : iter 60 47390682898 = iter 60 426516146081 := by
  decide +kernel
/-- Cell 18 at j = 313: u = 93347 + 313*524288 = 164195491, B = 94576602898, arrivals 135/322. -/
theorem cell18_arrivals :
    iter 135 94576602898 = 1 ∧ iter 322 851189426081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94576602898 ↔ P 851189426081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 94576602898 ≠ iter k 851189426081 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 313: u = 409824419 + 313*452984832 = 142194076835, B = 81903788257042, arrivals 224/186. -/
theorem cell28_arrivals :
    iter 224 81903788257042 = 1 ∧ iter 186 737134094313377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81903788257042 ↔ P 737134094313377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 223, value 2. -/
theorem cell28_meet : iter 223 81903788257042 = iter 223 737134094313377 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 313: [1, 3, 8, 9, 11, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 721810 ≠ iter k 6496289 ∧
    iter k 2891026 ≠ iter k 26019233 ∧
    iter k 92548882 ≠ iter k 832939937 ∧
    iter k 185003794 ≠ iter k 1665034145 ∧
    iter k 739143442 ≠ iter k 6652290977 ∧
    iter k 1481142034 ≠ iter k 13330278305 ∧
    iter k 23646727954 ≠ iter k 212820551585 ∧
    iter k 94576602898 ≠ iter k 851189426081 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ313

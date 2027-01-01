set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4063.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4063, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4063 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4063.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4063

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










/-- Cell 0 at j = 4063: u = 0 + 4063*2 = 8126, B = 4680658, arrivals 92/92. -/
theorem cell0_arrivals :
    iter 92 4680658 = 1 ∧ iter 92 42125921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4680658 ↔ P 42125921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 23, value 889598. -/
theorem cell0_meet : iter 23 4680658 = iter 23 42125921 := by
  decide +kernel
/-- Cell 1 at j = 4063: u = 1 + 4063*4 = 16253, B = 9361810, arrivals 193/193. -/
theorem cell1_arrivals :
    iter 193 9361810 = 1 ∧ iter 193 84256289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9361810 ↔ P 84256289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 34, value 70373. -/
theorem cell1_meet : iter 34 9361810 = iter 34 84256289 := by
  decide +kernel
/-- Cell 2 at j = 4063: u = 7 + 4063*8 = 32511, B = 18726418, arrivals 91/105. -/
theorem cell2_arrivals :
    iter 91 18726418 = 1 ∧ iter 105 168537761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18726418 ↔ P 168537761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 104, value 2. -/
theorem cell2_meet : iter 104 18726418 = iter 104 168537761 := by
  decide +kernel
/-- Cell 3 at j = 4063: u = 11 + 4063*16 = 65019, B = 37451026, arrivals 106/95. -/
theorem cell3_arrivals :
    iter 106 37451026 = 1 ∧ iter 95 337059233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37451026 ↔ P 337059233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37451026 ≠ iter k 337059233 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4063: u = 19 + 4063*32 = 130035, B = 74900242, arrivals 66/158. -/
theorem cell4_arrivals :
    iter 66 74900242 = 1 ∧ iter 158 674102177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74900242 ↔ P 674102177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 157, value 2. -/
theorem cell4_meet : iter 157 74900242 = iter 157 674102177 := by
  decide +kernel
/-- Cell 5 at j = 4063: u = 3 + 4063*64 = 260035, B = 149780242, arrivals 140/162. -/
theorem cell5_arrivals :
    iter 140 149780242 = 1 ∧ iter 162 1348022177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149780242 ↔ P 1348022177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 161, value 2. -/
theorem cell5_meet : iter 161 149780242 = iter 161 1348022177 := by
  decide +kernel
/-- Cell 6 at j = 4063: u = 99 + 4063*128 = 520163, B = 299613970, arrivals 125/125. -/
theorem cell6_arrivals :
    iter 125 299613970 = 1 ∧ iter 125 2696525729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299613970 ↔ P 2696525729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 6327119. -/
theorem cell6_meet : iter 23 299613970 = iter 23 2696525729 := by
  decide +kernel
/-- Cell 7 at j = 4063: u = 35 + 4063*256 = 1040163, B = 599133970, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 599133970 = 1 ∧ iter 126 5392205729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599133970 ↔ P 5392205729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 134957360. -/
theorem cell7_meet : iter 18 599133970 = iter 18 5392205729 := by
  decide +kernel
/-- Cell 8 at j = 4063: u = 419 + 4063*512 = 2080675, B = 1198468882, arrivals 200/127. -/
theorem cell8_arrivals :
    iter 200 1198468882 = 1 ∧ iter 127 10786219937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1198468882 ↔ P 10786219937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1198468882 ≠ iter k 10786219937 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4063: u = 675 + 4063*1024 = 4161187, B = 2396843794, arrivals 101/101. -/
theorem cell9_arrivals :
    iter 101 2396843794 = 1 ∧ iter 101 21571594145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2396843794 ↔ P 21571594145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 79, value 5357. -/
theorem cell9_meet : iter 79 2396843794 = iter 79 21571594145 := by
  decide +kernel
/-- Cell 10 at j = 4063: u = 163 + 4063*2048 = 8321187, B = 4793003794, arrivals 167/137. -/
theorem cell10_arrivals :
    iter 167 4793003794 = 1 ∧ iter 137 43137034145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4793003794 ↔ P 43137034145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 4793003794 = iter 166 43137034145 := by
  decide +kernel
/-- Cell 11 at j = 4063: u = 1187 + 4063*4096 = 16643235, B = 9586503442, arrivals 103/203. -/
theorem cell11_arrivals :
    iter 103 9586503442 = 1 ∧ iter 203 86278530977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9586503442 ↔ P 86278530977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 202, value 2. -/
theorem cell11_meet : iter 202 9586503442 = iter 202 86278530977 := by
  decide +kernel
/-- Cell 12 at j = 4063: u = 7331 + 4063*8192 = 33291427, B = 19175862034, arrivals 204/204. -/
theorem cell12_arrivals :
    iter 204 19175862034 = 1 ∧ iter 204 172582758305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19175862034 ↔ P 172582758305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 138, value 47. -/
theorem cell12_meet : iter 138 19175862034 = iter 138 172582758305 := by
  decide +kernel
/-- Cell 13 at j = 4063: u = 3235 + 4063*16384 = 66571427, B = 38345142034, arrivals 116/148. -/
theorem cell13_arrivals :
    iter 116 38345142034 = 1 ∧ iter 148 345106278305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38345142034 ↔ P 345106278305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 147, value 2. -/
theorem cell13_meet : iter 147 38345142034 = iter 147 345106278305 := by
  decide +kernel
/-- Cell 14 at j = 4063: u = 11427 + 4063*32768 = 133147811, B = 76693139218, arrivals 206/233. -/
theorem cell14_arrivals :
    iter 206 76693139218 = 1 ∧ iter 233 690238252961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76693139218 ↔ P 690238252961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 76693139218 ≠ iter k 690238252961 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4063: u = 27811 + 4063*131072 = 532573347, B = 306762247954, arrivals 235/119. -/
theorem cell16_arrivals :
    iter 235 306762247954 = 1 ∧ iter 119 2760860231585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306762247954 ↔ P 2760860231585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 234, value 2. -/
theorem cell16_meet : iter 234 306762247954 = iter 234 2760860231585 := by
  decide +kernel
/-- Cell 17 at j = 4063: u = 224419 + 4063*262144 = 1065315491, B = 613621722898, arrivals 174/174. -/
theorem cell17_arrivals :
    iter 174 613621722898 = 1 ∧ iter 174 5522595506081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613621722898 ↔ P 5522595506081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 64, value 184919375. -/
theorem cell17_meet : iter 64 613621722898 = iter 64 5522595506081 := by
  decide +kernel
/-- Cell 18 at j = 4063: u = 93347 + 4063*524288 = 2130275491, B = 1227038682898, arrivals 110/153. -/
theorem cell18_arrivals :
    iter 110 1227038682898 = 1 ∧ iter 153 11043348146081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1227038682898 ↔ P 11043348146081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1227038682898 ≠ iter k 11043348146081 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4063: u = 409824419 + 4063*452984832 = 1840887196835, B = 1060351025377042, arrivals 196/234. -/
theorem cell28_arrivals :
    iter 196 1060351025377042 = 1 ∧ iter 234 9543159228393377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1060351025377042 ↔ P 9543159228393377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 233, value 2. -/
theorem cell28_meet : iter 233 1060351025377042 = iter 233 9543159228393377 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 4063: [3, 8, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 37451026 ≠ iter k 337059233 ∧
    iter k 1198468882 ≠ iter k 10786219937 ∧
    iter k 76693139218 ≠ iter k 690238252961 ∧
    iter k 1227038682898 ≠ iter k 11043348146081 :=
  ⟨cell3_never_meet k, cell8_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4063

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1033.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1033, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1033 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1033.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1033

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










/-- Cell 0 at j = 1033: u = 0 + 1033*2 = 2066, B = 1190098, arrivals 98/114. -/
theorem cell0_arrivals :
    iter 98 1190098 = 1 ∧ iter 114 10710881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1190098 ↔ P 10710881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 113, value 2. -/
theorem cell0_meet : iter 113 1190098 = iter 113 10710881 := by
  decide +kernel
/-- Cell 1 at j = 1033: u = 1 + 1033*4 = 4133, B = 2380690, arrivals 126/115. -/
theorem cell1_arrivals :
    iter 126 2380690 = 1 ∧ iter 115 21426209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2380690 ↔ P 21426209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2380690 ≠ iter k 21426209 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1033: u = 7 + 1033*8 = 8271, B = 4764178, arrivals 127/211. -/
theorem cell2_arrivals :
    iter 127 4764178 = 1 ∧ iter 211 42877601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4764178 ↔ P 42877601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 210, value 2. -/
theorem cell2_meet : iter 210 4764178 = iter 210 42877601 := by
  decide +kernel
/-- Cell 3 at j = 1033: u = 11 + 1033*16 = 16539, B = 9526546, arrivals 101/101. -/
theorem cell3_arrivals :
    iter 101 9526546 = 1 ∧ iter 101 85738913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9526546 ↔ P 85738913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 25, value 1357949. -/
theorem cell3_meet : iter 25 9526546 = iter 25 85738913 := by
  decide +kernel
/-- Cell 4 at j = 1033: u = 19 + 1033*32 = 33075, B = 19051282, arrivals 118/156. -/
theorem cell4_arrivals :
    iter 118 19051282 = 1 ∧ iter 156 171461537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19051282 ↔ P 171461537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 155, value 2. -/
theorem cell4_meet : iter 155 19051282 = iter 155 171461537 := by
  decide +kernel
/-- Cell 5 at j = 1033: u = 3 + 1033*64 = 66115, B = 38082322, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 38082322 = 1 ∧ iter 119 342740897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38082322 ↔ P 342740897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 6433649. -/
theorem cell5_meet : iter 20 38082322 = iter 20 342740897 := by
  decide +kernel
/-- Cell 6 at j = 1033: u = 99 + 1033*128 = 132323, B = 76218130, arrivals 161/58. -/
theorem cell6_arrivals :
    iter 161 76218130 = 1 ∧ iter 58 685963169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76218130 ↔ P 685963169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 76218130 ≠ iter k 685963169 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1033: u = 35 + 1033*256 = 264483, B = 152342290, arrivals 178/178. -/
theorem cell7_arrivals :
    iter 178 152342290 = 1 ∧ iter 178 1371080609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152342290 ↔ P 1371080609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 22877147. -/
theorem cell7_meet : iter 17 152342290 = iter 17 1371080609 := by
  decide +kernel
/-- Cell 8 at j = 1033: u = 419 + 1033*512 = 529315, B = 304885522, arrivals 103/103. -/
theorem cell8_arrivals :
    iter 103 304885522 = 1 ∧ iter 103 2743969697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304885522 ↔ P 2743969697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 17169176. -/
theorem cell8_meet : iter 20 304885522 = iter 20 2743969697 := by
  decide +kernel
/-- Cell 9 at j = 1033: u = 675 + 1033*1024 = 1058467, B = 609677074, arrivals 134/134. -/
theorem cell9_arrivals :
    iter 134 609677074 = 1 ∧ iter 134 5487093665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609677074 ↔ P 5487093665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 17166530. -/
theorem cell9_meet : iter 21 609677074 = iter 21 5487093665 := by
  decide +kernel
/-- Cell 10 at j = 1033: u = 163 + 1033*2048 = 2115747, B = 1218670354, arrivals 181/181. -/
theorem cell10_arrivals :
    iter 181 1218670354 = 1 ∧ iter 181 10968033185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1218670354 ↔ P 10968033185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 35, value 13741022. -/
theorem cell10_meet : iter 35 1218670354 = iter 35 10968033185 := by
  decide +kernel
/-- Cell 11 at j = 1033: u = 1187 + 1033*4096 = 4232355, B = 2437836562, arrivals 125/274. -/
theorem cell11_arrivals :
    iter 125 2437836562 = 1 ∧ iter 274 21940529057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2437836562 ↔ P 21940529057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2437836562 ≠ iter k 21940529057 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1033: u = 7331 + 1033*8192 = 8469667, B = 4878528274, arrivals 110/137. -/
theorem cell12_arrivals :
    iter 110 4878528274 = 1 ∧ iter 137 43906754465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4878528274 ↔ P 43906754465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4878528274 ≠ iter k 43906754465 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1033: u = 3235 + 1033*16384 = 16927907, B = 9750474514, arrivals 127/146. -/
theorem cell13_arrivals :
    iter 127 9750474514 = 1 ∧ iter 146 87754270625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9750474514 ↔ P 87754270625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9750474514 ≠ iter k 87754270625 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1033: u = 11427 + 1033*32768 = 33860771, B = 19503804178, arrivals 128/185. -/
theorem cell14_arrivals :
    iter 128 19503804178 = 1 ∧ iter 185 175534237601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19503804178 ↔ P 175534237601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 19503804178 ≠ iter k 175534237601 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1033: u = 27811 + 1033*131072 = 135425187, B = 78004907794, arrivals 198/149. -/
theorem cell16_arrivals :
    iter 198 78004907794 = 1 ∧ iter 149 702044170145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78004907794 ↔ P 702044170145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 78004907794 ≠ iter k 702044170145 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1033: u = 224419 + 1033*262144 = 271019171, B = 156107042578, arrivals 115/134. -/
theorem cell17_arrivals :
    iter 115 156107042578 = 1 ∧ iter 134 1404963383201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156107042578 ↔ P 1404963383201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 156107042578 ≠ iter k 1404963383201 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1033: u = 93347 + 1033*524288 = 541682851, B = 312009322258, arrivals 170/189. -/
theorem cell18_arrivals :
    iter 170 312009322258 = 1 ∧ iter 189 2808083900321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312009322258 ↔ P 2808083900321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 312009322258 ≠ iter k 2808083900321 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1033: u = 409824419 + 1033*452984832 = 468343155875, B = 269765657784082, arrivals 362/175. -/
theorem cell28_arrivals :
    iter 362 269765657784082 = 1 ∧ iter 175 2427890920056737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269765657784082 ↔ P 2427890920056737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 269765657784082 ≠ iter k 2427890920056737 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1033: [1, 6, 11, 12, 13, 14, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2380690 ≠ iter k 21426209 ∧
    iter k 76218130 ≠ iter k 685963169 ∧
    iter k 2437836562 ≠ iter k 21940529057 ∧
    iter k 4878528274 ≠ iter k 43906754465 ∧
    iter k 9750474514 ≠ iter k 87754270625 ∧
    iter k 19503804178 ≠ iter k 175534237601 ∧
    iter k 78004907794 ≠ iter k 702044170145 ∧
    iter k 156107042578 ≠ iter k 1404963383201 ∧
    iter k 312009322258 ≠ iter k 2808083900321 ∧
    iter k 269765657784082 ≠ iter k 2427890920056737 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1033

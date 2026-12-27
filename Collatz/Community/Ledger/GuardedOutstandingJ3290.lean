set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3290.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3290, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3290 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3290.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3290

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










/-- Cell 0 at j = 3290: u = 0 + 3290*2 = 6580, B = 3790162, arrivals 95/95. -/
theorem cell0_arrivals :
    iter 95 3790162 = 1 ∧ iter 95 34111457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3790162 ↔ P 34111457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 42, value 730181. -/
theorem cell0_meet : iter 42 3790162 = iter 42 34111457 := by
  decide +kernel
/-- Cell 1 at j = 3290: u = 1 + 3290*4 = 13161, B = 7580818, arrivals 88/72. -/
theorem cell1_arrivals :
    iter 88 7580818 = 1 ∧ iter 72 68227361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7580818 ↔ P 68227361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 87, value 2. -/
theorem cell1_meet : iter 87 7580818 = iter 87 68227361 := by
  decide +kernel
/-- Cell 2 at j = 3290: u = 7 + 3290*8 = 26327, B = 15164434, arrivals 135/154. -/
theorem cell2_arrivals :
    iter 135 15164434 = 1 ∧ iter 154 136479905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15164434 ↔ P 136479905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15164434 ≠ iter k 136479905 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3290: u = 11 + 3290*16 = 52651, B = 30327058, arrivals 174/90. -/
theorem cell3_arrivals :
    iter 174 30327058 = 1 ∧ iter 90 272943521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30327058 ↔ P 272943521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 173, value 2. -/
theorem cell3_meet : iter 173 30327058 = iter 173 272943521 := by
  decide +kernel
/-- Cell 4 at j = 3290: u = 19 + 3290*32 = 105299, B = 60652306, arrivals 91/137. -/
theorem cell4_arrivals :
    iter 91 60652306 = 1 ∧ iter 137 545870753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60652306 ↔ P 545870753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 136, value 2. -/
theorem cell4_meet : iter 136 60652306 = iter 136 545870753 := by
  decide +kernel
/-- Cell 5 at j = 3290: u = 3 + 3290*64 = 210563, B = 121284370, arrivals 108/157. -/
theorem cell5_arrivals :
    iter 108 121284370 = 1 ∧ iter 157 1091559329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121284370 ↔ P 1091559329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 121284370 ≠ iter k 1091559329 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3290: u = 99 + 3290*128 = 421219, B = 242622226, arrivals 77/77. -/
theorem cell6_arrivals :
    iter 77 242622226 = 1 ∧ iter 77 2183600033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242622226 ↔ P 2183600033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 38, value 1025876. -/
theorem cell6_meet : iter 38 242622226 = iter 38 2183600033 := by
  decide +kernel
/-- Cell 7 at j = 3290: u = 35 + 3290*256 = 842275, B = 485150482, arrivals 178/178. -/
theorem cell7_arrivals :
    iter 178 485150482 = 1 ∧ iter 178 4366354337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485150482 ↔ P 4366354337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 29, value 12966581. -/
theorem cell7_meet : iter 29 485150482 = iter 29 4366354337 := by
  decide +kernel
/-- Cell 8 at j = 3290: u = 419 + 3290*512 = 1684899, B = 970501906, arrivals 179/179. -/
theorem cell8_arrivals :
    iter 179 970501906 = 1 ∧ iter 179 8734517153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 970501906 ↔ P 8734517153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 38, value 12310670. -/
theorem cell8_meet : iter 38 970501906 = iter 38 8734517153 := by
  decide +kernel
/-- Cell 9 at j = 3290: u = 675 + 3290*1024 = 3369635, B = 1940909842, arrivals 180/150. -/
theorem cell9_arrivals :
    iter 180 1940909842 = 1 ∧ iter 150 17468188577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1940909842 ↔ P 17468188577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 179, value 2. -/
theorem cell9_meet : iter 179 1940909842 = iter 179 17468188577 := by
  decide +kernel
/-- Cell 10 at j = 3290: u = 163 + 3290*2048 = 6738083, B = 3881135890, arrivals 170/170. -/
theorem cell10_arrivals :
    iter 170 3881135890 = 1 ∧ iter 170 34930223009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3881135890 ↔ P 34930223009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 89, value 6176. -/
theorem cell10_meet : iter 89 3881135890 = iter 89 34930223009 := by
  decide +kernel
/-- Cell 11 at j = 3290: u = 1187 + 3290*4096 = 13477027, B = 7762767634, arrivals 220/114. -/
theorem cell11_arrivals :
    iter 220 7762767634 = 1 ∧ iter 114 69864908705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7762767634 ↔ P 69864908705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 219, value 2. -/
theorem cell11_meet : iter 219 7762767634 = iter 219 69864908705 := by
  decide +kernel
/-- Cell 12 at j = 3290: u = 7331 + 3290*8192 = 26959011, B = 15528390418, arrivals 183/183. -/
theorem cell12_arrivals :
    iter 183 15528390418 = 1 ∧ iter 183 139755513761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15528390418 ↔ P 139755513761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 118, value 1982. -/
theorem cell12_meet : iter 118 15528390418 = iter 118 139755513761 := by
  decide +kernel
/-- Cell 13 at j = 3290: u = 3235 + 3290*16384 = 53906595, B = 31050198802, arrivals 116/165. -/
theorem cell13_arrivals :
    iter 116 31050198802 = 1 ∧ iter 165 279451789217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31050198802 ↔ P 279451789217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31050198802 ≠ iter k 279451789217 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3290: u = 11427 + 3290*32768 = 107818147, B = 62103252754, arrivals 101/101. -/
theorem cell14_arrivals :
    iter 101 62103252754 = 1 ∧ iter 101 558929274785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62103252754 ↔ P 558929274785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 58, value 1643042. -/
theorem cell14_meet : iter 58 62103252754 = iter 58 558929274785 := by
  decide +kernel
/-- Cell 16 at j = 3290: u = 27811 + 3290*131072 = 431254691, B = 248402702098, arrivals 157/233. -/
theorem cell16_arrivals :
    iter 157 248402702098 = 1 ∧ iter 233 2235624318881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248402702098 ↔ P 2235624318881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 232, value 2. -/
theorem cell16_meet : iter 232 248402702098 = iter 232 2235624318881 := by
  decide +kernel
/-- Cell 17 at j = 3290: u = 224419 + 3290*262144 = 862678179, B = 496902631186, arrivals 188/188. -/
theorem cell17_arrivals :
    iter 188 496902631186 = 1 ∧ iter 188 4472123680673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496902631186 ↔ P 4472123680673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 159, value 911. -/
theorem cell17_meet : iter 159 496902631186 = iter 159 4472123680673 := by
  decide +kernel
/-- Cell 18 at j = 3290: u = 93347 + 3290*524288 = 1725000867, B = 993600499474, arrivals 178/173. -/
theorem cell18_arrivals :
    iter 178 993600499474 = 1 ∧ iter 173 8942404495265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 993600499474 ↔ P 8942404495265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 993600499474 ≠ iter k 8942404495265 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3290: u = 409824419 + 3290*452984832 = 1490729921699, B = 858660434898706, arrivals 194/294. -/
theorem cell28_arrivals :
    iter 194 858660434898706 = 1 ∧ iter 294 7727943914088353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 858660434898706 ↔ P 7727943914088353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 293, value 2. -/
theorem cell28_meet : iter 293 858660434898706 = iter 293 7727943914088353 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3290: [2, 5, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15164434 ≠ iter k 136479905 ∧
    iter k 121284370 ≠ iter k 1091559329 ∧
    iter k 31050198802 ≠ iter k 279451789217 ∧
    iter k 993600499474 ≠ iter k 8942404495265 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3290

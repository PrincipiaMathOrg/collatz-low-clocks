set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1111.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1111, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1111 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1111.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1111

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










/-- Cell 0 at j = 1111: u = 0 + 1111*2 = 2222, B = 1279954, arrivals 225/52. -/
theorem cell0_arrivals :
    iter 225 1279954 = 1 ∧ iter 52 11519585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1279954 ↔ P 11519585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1279954 ≠ iter k 11519585 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1111: u = 1 + 1111*4 = 4445, B = 2560402, arrivals 115/96. -/
theorem cell1_arrivals :
    iter 115 2560402 = 1 ∧ iter 96 23043617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2560402 ↔ P 23043617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2560402 ≠ iter k 23043617 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1111: u = 7 + 1111*8 = 8895, B = 5123602, arrivals 154/70. -/
theorem cell2_arrivals :
    iter 154 5123602 = 1 ∧ iter 70 46112417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5123602 ↔ P 46112417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 5123602 = iter 153 46112417 := by
  decide +kernel
/-- Cell 3 at j = 1111: u = 11 + 1111*16 = 17787, B = 10245394, arrivals 87/125. -/
theorem cell3_arrivals :
    iter 87 10245394 = 1 ∧ iter 125 92208545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10245394 ↔ P 92208545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 124, value 2. -/
theorem cell3_meet : iter 124 10245394 = iter 124 92208545 := by
  decide +kernel
/-- Cell 4 at j = 1111: u = 19 + 1111*32 = 35571, B = 20488978, arrivals 88/99. -/
theorem cell4_arrivals :
    iter 88 20488978 = 1 ∧ iter 99 184400801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20488978 ↔ P 184400801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 20488978 ≠ iter k 184400801 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1111: u = 3 + 1111*64 = 71107, B = 40957714, arrivals 165/157. -/
theorem cell5_arrivals :
    iter 165 40957714 = 1 ∧ iter 157 368619425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40957714 ↔ P 368619425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 164, value 2. -/
theorem cell5_meet : iter 164 40957714 = iter 164 368619425 := by
  decide +kernel
/-- Cell 6 at j = 1111: u = 99 + 1111*128 = 142307, B = 81968914, arrivals 166/74. -/
theorem cell6_arrivals :
    iter 166 81968914 = 1 ∧ iter 74 737720225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81968914 ↔ P 737720225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 165, value 2. -/
theorem cell6_meet : iter 165 81968914 = iter 165 737720225 := by
  decide +kernel
/-- Cell 7 at j = 1111: u = 35 + 1111*256 = 284451, B = 163843858, arrivals 159/59. -/
theorem cell7_arrivals :
    iter 159 163843858 = 1 ∧ iter 59 1474594721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163843858 ↔ P 1474594721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 158, value 2. -/
theorem cell7_meet : iter 158 163843858 = iter 158 1474594721 := by
  decide +kernel
/-- Cell 8 at j = 1111: u = 419 + 1111*512 = 569251, B = 327888658, arrivals 141/92. -/
theorem cell8_arrivals :
    iter 141 327888658 = 1 ∧ iter 92 2950997921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327888658 ↔ P 2950997921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 327888658 ≠ iter k 2950997921 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1111: u = 675 + 1111*1024 = 1138339, B = 655683346, arrivals 161/93. -/
theorem cell9_arrivals :
    iter 161 655683346 = 1 ∧ iter 93 5901150113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 655683346 ↔ P 5901150113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 160, value 2. -/
theorem cell9_meet : iter 160 655683346 = iter 160 5901150113 := by
  decide +kernel
/-- Cell 10 at j = 1111: u = 163 + 1111*2048 = 2275491, B = 1310682898, arrivals 143/94. -/
theorem cell10_arrivals :
    iter 143 1310682898 = 1 ∧ iter 94 11796146081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1310682898 ↔ P 11796146081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1310682898 ≠ iter k 11796146081 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1111: u = 1187 + 1111*4096 = 4551843, B = 2621861650, arrivals 152/171. -/
theorem cell11_arrivals :
    iter 152 2621861650 = 1 ∧ iter 171 23596754849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2621861650 ↔ P 23596754849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2621861650 ≠ iter k 23596754849 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1111: u = 7331 + 1111*8192 = 9108643, B = 5246578450, arrivals 164/134. -/
theorem cell12_arrivals :
    iter 164 5246578450 = 1 ∧ iter 134 47219206049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5246578450 ↔ P 47219206049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 2. -/
theorem cell12_meet : iter 163 5246578450 = iter 163 47219206049 := by
  decide +kernel
/-- Cell 13 at j = 1111: u = 3235 + 1111*16384 = 18205859, B = 10486574866, arrivals 149/149. -/
theorem cell13_arrivals :
    iter 149 10486574866 = 1 ∧ iter 149 94379173793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10486574866 ↔ P 94379173793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 71, value 222203. -/
theorem cell13_meet : iter 71 10486574866 = iter 71 94379173793 := by
  decide +kernel
/-- Cell 14 at j = 1111: u = 11427 + 1111*32768 = 36416675, B = 20976004882, arrivals 239/109. -/
theorem cell14_arrivals :
    iter 239 20976004882 = 1 ∧ iter 109 188784043937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20976004882 ↔ P 188784043937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 238, value 2. -/
theorem cell14_meet : iter 238 20976004882 = iter 238 188784043937 := by
  decide +kernel
/-- Cell 16 at j = 1111: u = 27811 + 1111*131072 = 145648803, B = 83893710610, arrivals 157/241. -/
theorem cell16_arrivals :
    iter 157 83893710610 = 1 ∧ iter 241 755043395489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83893710610 ↔ P 755043395489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 240, value 2. -/
theorem cell16_meet : iter 240 83893710610 = iter 240 755043395489 := by
  decide +kernel
/-- Cell 17 at j = 1111: u = 224419 + 1111*262144 = 291466403, B = 167884648210, arrivals 112/223. -/
theorem cell17_arrivals :
    iter 112 167884648210 = 1 ∧ iter 223 1510961833889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167884648210 ↔ P 1510961833889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 167884648210 ≠ iter k 1510961833889 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1111: u = 93347 + 1111*524288 = 582577315, B = 335564533522, arrivals 113/113. -/
theorem cell18_arrivals :
    iter 113 335564533522 = 1 ∧ iter 113 3020080801697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335564533522 ↔ P 3020080801697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 63, value 30827. -/
theorem cell18_meet : iter 63 335564533522 = iter 63 3020080801697 := by
  decide +kernel
/-- Cell 28 at j = 1111: u = 409824419 + 1111*452984832 = 503675972771, B = 290117360316178, arrivals 275/243. -/
theorem cell28_arrivals :
    iter 275 290117360316178 = 1 ∧ iter 243 2611056242845601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290117360316178 ↔ P 2611056242845601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 274, value 2. -/
theorem cell28_meet : iter 274 290117360316178 = iter 274 2611056242845601 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1111: [0, 1, 4, 8, 10, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1279954 ≠ iter k 11519585 ∧
    iter k 2560402 ≠ iter k 23043617 ∧
    iter k 20488978 ≠ iter k 184400801 ∧
    iter k 327888658 ≠ iter k 2950997921 ∧
    iter k 1310682898 ≠ iter k 11796146081 ∧
    iter k 2621861650 ≠ iter k 23596754849 ∧
    iter k 167884648210 ≠ iter k 1510961833889 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1111

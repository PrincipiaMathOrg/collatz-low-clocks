set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 40.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 40, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 40 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 40.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ40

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










/-- Cell 0 at j = 40: u = 0 + 40*2 = 80, B = 46162, arrivals 76/122. -/
theorem cell0_arrivals :
    iter 76 46162 = 1 ∧ iter 122 415457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46162 ↔ P 415457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 46162 = iter 121 415457 := by
  decide +kernel
/-- Cell 1 at j = 40: u = 1 + 40*4 = 161, B = 92818, arrivals 134/58. -/
theorem cell1_arrivals :
    iter 134 92818 = 1 ∧ iter 58 835361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92818 ↔ P 835361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 133, value 2. -/
theorem cell1_meet : iter 133 92818 = iter 133 835361 := by
  decide +kernel
/-- Cell 2 at j = 40: u = 7 + 40*8 = 327, B = 188434, arrivals 43/116. -/
theorem cell2_arrivals :
    iter 43 188434 = 1 ∧ iter 116 1695905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188434 ↔ P 1695905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 188434 ≠ iter k 1695905 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 40: u = 11 + 40*16 = 651, B = 375058, arrivals 90/74. -/
theorem cell3_arrivals :
    iter 90 375058 = 1 ∧ iter 74 3375521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375058 ↔ P 3375521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 89, value 2. -/
theorem cell3_meet : iter 89 375058 = iter 89 3375521 := by
  decide +kernel
/-- Cell 4 at j = 40: u = 19 + 40*32 = 1299, B = 748306, arrivals 75/75. -/
theorem cell4_arrivals :
    iter 75 748306 = 1 ∧ iter 75 6734753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 748306 ↔ P 6734753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 37, value 56954. -/
theorem cell4_meet : iter 37 748306 = iter 37 6734753 := by
  decide +kernel
/-- Cell 5 at j = 40: u = 3 + 40*64 = 2563, B = 1476370, arrivals 73/176. -/
theorem cell5_arrivals :
    iter 73 1476370 = 1 ∧ iter 176 13287329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1476370 ↔ P 13287329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 1476370 ≠ iter k 13287329 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 40: u = 99 + 40*128 = 5219, B = 3006226, arrivals 109/109. -/
theorem cell6_arrivals :
    iter 109 3006226 = 1 ∧ iter 109 27056033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3006226 ↔ P 27056033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 152543. -/
theorem cell6_meet : iter 36 3006226 = iter 36 27056033 := by
  decide +kernel
/-- Cell 7 at j = 40: u = 35 + 40*256 = 10275, B = 5918482, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 5918482 = 1 ∧ iter 121 53266337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5918482 ↔ P 53266337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 592517. -/
theorem cell7_meet : iter 16 5918482 = iter 16 53266337 := by
  decide +kernel
/-- Cell 8 at j = 40: u = 419 + 40*512 = 20899, B = 12037906, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 12037906 = 1 ∧ iter 111 108341153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12037906 ↔ P 108341153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 903863. -/
theorem cell8_meet : iter 18 12037906 = iter 18 108341153 := by
  decide +kernel
/-- Cell 9 at j = 40: u = 675 + 40*1024 = 41635, B = 23981842, arrivals 115/80. -/
theorem cell9_arrivals :
    iter 115 23981842 = 1 ∧ iter 80 215836577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23981842 ↔ P 215836577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 23981842 ≠ iter k 215836577 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 40: u = 163 + 40*2048 = 82083, B = 47279890, arrivals 124/100. -/
theorem cell10_arrivals :
    iter 124 47279890 = 1 ∧ iter 100 425519009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47279890 ↔ P 425519009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 123, value 2. -/
theorem cell10_meet : iter 123 47279890 = iter 123 425519009 := by
  decide +kernel
/-- Cell 11 at j = 40: u = 1187 + 40*4096 = 165027, B = 95055634, arrivals 87/114. -/
theorem cell11_arrivals :
    iter 87 95055634 = 1 ∧ iter 114 855500705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95055634 ↔ P 855500705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 95055634 ≠ iter k 855500705 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 40: u = 7331 + 40*8192 = 335011, B = 192966418, arrivals 53/153. -/
theorem cell12_arrivals :
    iter 53 192966418 = 1 ∧ iter 153 1736697761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192966418 ↔ P 1736697761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 152, value 2. -/
theorem cell12_meet : iter 152 192966418 = iter 152 1736697761 := by
  decide +kernel
/-- Cell 13 at j = 40: u = 3235 + 40*16384 = 658595, B = 379350802, arrivals 192/138. -/
theorem cell13_arrivals :
    iter 192 379350802 = 1 ∧ iter 138 3414157217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379350802 ↔ P 3414157217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 191, value 2. -/
theorem cell13_meet : iter 191 379350802 = iter 191 3414157217 := by
  decide +kernel
/-- Cell 14 at j = 40: u = 11427 + 40*32768 = 1322147, B = 761556754, arrivals 193/90. -/
theorem cell14_arrivals :
    iter 193 761556754 = 1 ∧ iter 90 6854010785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 761556754 ↔ P 6854010785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 761556754 ≠ iter k 6854010785 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 40: u = 27811 + 40*131072 = 5270691, B = 3035918098, arrivals 130/106. -/
theorem cell16_arrivals :
    iter 130 3035918098 = 1 ∧ iter 106 27323262881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3035918098 ↔ P 27323262881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 129, value 2. -/
theorem cell16_meet : iter 129 3035918098 = iter 129 27323262881 := by
  decide +kernel
/-- Cell 17 at j = 40: u = 224419 + 40*262144 = 10710179, B = 6169063186, arrivals 93/158. -/
theorem cell17_arrivals :
    iter 93 6169063186 = 1 ∧ iter 158 55521568673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6169063186 ↔ P 55521568673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 6169063186 ≠ iter k 55521568673 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 40: u = 93347 + 40*524288 = 21064867, B = 12133363474, arrivals 124/124. -/
theorem cell18_arrivals :
    iter 124 12133363474 = 1 ∧ iter 124 109200271265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12133363474 ↔ P 109200271265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 40, value 475031. -/
theorem cell18_meet : iter 40 12133363474 = iter 40 109200271265 := by
  decide +kernel
/-- Cell 28 at j = 40: u = 409824419 + 40*452984832 = 18529217699, B = 10672829394706, arrivals 240/240. -/
theorem cell28_arrivals :
    iter 240 10672829394706 = 1 ∧ iter 240 96055464552353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10672829394706 ↔ P 96055464552353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 5014193186. -/
theorem cell28_meet : iter 38 10672829394706 = iter 38 96055464552353 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 40: [2, 5, 9, 11, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 188434 ≠ iter k 1695905 ∧
    iter k 1476370 ≠ iter k 13287329 ∧
    iter k 23981842 ≠ iter k 215836577 ∧
    iter k 95055634 ≠ iter k 855500705 ∧
    iter k 761556754 ≠ iter k 6854010785 ∧
    iter k 6169063186 ≠ iter k 55521568673 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ40

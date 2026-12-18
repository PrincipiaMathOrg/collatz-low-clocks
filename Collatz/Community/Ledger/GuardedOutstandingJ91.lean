set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 91.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 91, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 91 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 91.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ91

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










/-- Cell 0 at j = 91: u = 0 + 91*2 = 182, B = 104914, arrivals 39/101. -/
theorem cell0_arrivals :
    iter 39 104914 = 1 ∧ iter 101 944225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104914 ↔ P 944225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 100, value 2. -/
theorem cell0_meet : iter 100 104914 = iter 100 944225 := by
  decide +kernel
/-- Cell 1 at j = 91: u = 1 + 91*4 = 365, B = 210322, arrivals 48/56. -/
theorem cell1_arrivals :
    iter 48 210322 = 1 ∧ iter 56 1892897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210322 ↔ P 1892897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 55, value 2. -/
theorem cell1_meet : iter 55 210322 = iter 55 1892897 := by
  decide +kernel
/-- Cell 2 at j = 91: u = 7 + 91*8 = 735, B = 423442, arrivals 57/103. -/
theorem cell2_arrivals :
    iter 57 423442 = 1 ∧ iter 103 3810977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423442 ↔ P 3810977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 102, value 2. -/
theorem cell2_meet : iter 102 423442 = iter 102 3810977 := by
  decide +kernel
/-- Cell 3 at j = 91: u = 11 + 91*16 = 1467, B = 845074, arrivals 72/126. -/
theorem cell3_arrivals :
    iter 72 845074 = 1 ∧ iter 126 7605665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 845074 ↔ P 7605665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 125, value 2. -/
theorem cell3_meet : iter 125 845074 = iter 125 7605665 := by
  decide +kernel
/-- Cell 4 at j = 91: u = 19 + 91*32 = 2931, B = 1688338, arrivals 59/89. -/
theorem cell4_arrivals :
    iter 59 1688338 = 1 ∧ iter 89 15195041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1688338 ↔ P 15195041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 88, value 2. -/
theorem cell4_meet : iter 88 1688338 = iter 88 15195041 := by
  decide +kernel
/-- Cell 5 at j = 91: u = 3 + 91*64 = 5827, B = 3356434, arrivals 190/163. -/
theorem cell5_arrivals :
    iter 190 3356434 = 1 ∧ iter 163 30207905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3356434 ↔ P 30207905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 3356434 ≠ iter k 30207905 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 91: u = 99 + 91*128 = 11747, B = 6766354, arrivals 202/75. -/
theorem cell6_arrivals :
    iter 202 6766354 = 1 ∧ iter 75 60897185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6766354 ↔ P 60897185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 6766354 ≠ iter k 60897185 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 91: u = 35 + 91*256 = 23331, B = 13438738, arrivals 138/138. -/
theorem cell7_arrivals :
    iter 138 13438738 = 1 ∧ iter 138 120948641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13438738 ↔ P 120948641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 132, value 20. -/
theorem cell7_meet : iter 132 13438738 = iter 132 120948641 := by
  decide +kernel
/-- Cell 8 at j = 91: u = 419 + 91*512 = 47011, B = 27078418, arrivals 109/131. -/
theorem cell8_arrivals :
    iter 109 27078418 = 1 ∧ iter 131 243705761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27078418 ↔ P 243705761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 130, value 2. -/
theorem cell8_meet : iter 130 27078418 = iter 130 243705761 := by
  decide +kernel
/-- Cell 9 at j = 91: u = 675 + 91*1024 = 93859, B = 54062866, arrivals 167/129. -/
theorem cell9_arrivals :
    iter 167 54062866 = 1 ∧ iter 129 486565793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54062866 ↔ P 486565793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 166, value 2. -/
theorem cell9_meet : iter 166 54062866 = iter 166 486565793 := by
  decide +kernel
/-- Cell 10 at j = 91: u = 163 + 91*2048 = 186531, B = 107441938, arrivals 111/149. -/
theorem cell10_arrivals :
    iter 111 107441938 = 1 ∧ iter 149 966977441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107441938 ↔ P 966977441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 148, value 2. -/
theorem cell10_meet : iter 148 107441938 = iter 148 966977441 := by
  decide +kernel
/-- Cell 11 at j = 91: u = 1187 + 91*4096 = 373923, B = 215379730, arrivals 104/142. -/
theorem cell11_arrivals :
    iter 104 215379730 = 1 ∧ iter 142 1938417569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215379730 ↔ P 1938417569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 141, value 2. -/
theorem cell11_meet : iter 141 215379730 = iter 141 1938417569 := by
  decide +kernel
/-- Cell 12 at j = 91: u = 7331 + 91*8192 = 752803, B = 433614610, arrivals 200/151. -/
theorem cell12_arrivals :
    iter 200 433614610 = 1 ∧ iter 151 3902531489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433614610 ↔ P 3902531489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 433614610 ≠ iter k 3902531489 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 91: u = 3235 + 91*16384 = 1494179, B = 860647186, arrivals 144/152. -/
theorem cell13_arrivals :
    iter 144 860647186 = 1 ∧ iter 152 7745824673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 860647186 ↔ P 7745824673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 151, value 2. -/
theorem cell13_meet : iter 151 860647186 = iter 151 7745824673 := by
  decide +kernel
/-- Cell 14 at j = 91: u = 11427 + 91*32768 = 2993315, B = 1724149522, arrivals 164/164. -/
theorem cell14_arrivals :
    iter 164 1724149522 = 1 ∧ iter 164 15517345697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1724149522 ↔ P 15517345697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 87, value 10973. -/
theorem cell14_meet : iter 87 1724149522 = iter 87 15517345697 := by
  decide +kernel
/-- Cell 16 at j = 91: u = 27811 + 91*131072 = 11955363, B = 6886289170, arrivals 193/193. -/
theorem cell16_arrivals :
    iter 193 6886289170 = 1 ∧ iter 193 61976602529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6886289170 ↔ P 61976602529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 13633283. -/
theorem cell16_meet : iter 28 6886289170 = iter 28 61976602529 := by
  decide +kernel
/-- Cell 17 at j = 91: u = 224419 + 91*262144 = 24079523, B = 13869805330, arrivals 194/156. -/
theorem cell17_arrivals :
    iter 194 13869805330 = 1 ∧ iter 156 124828247969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13869805330 ↔ P 124828247969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 193, value 2. -/
theorem cell17_meet : iter 193 13869805330 = iter 193 124828247969 := by
  decide +kernel
/-- Cell 18 at j = 91: u = 93347 + 91*524288 = 47803555, B = 27534847762, arrivals 176/241. -/
theorem cell18_arrivals :
    iter 176 27534847762 = 1 ∧ iter 241 247813629857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27534847762 ↔ P 247813629857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 27534847762 ≠ iter k 247813629857 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 91: u = 409824419 + 91*452984832 = 41631444131, B = 23979711819538, arrivals 208/265. -/
theorem cell28_arrivals :
    iter 208 23979711819538 = 1 ∧ iter 265 215817406375841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23979711819538 ↔ P 215817406375841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 23979711819538 ≠ iter k 215817406375841 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 91: [5, 6, 12, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3356434 ≠ iter k 30207905 ∧
    iter k 6766354 ≠ iter k 60897185 ∧
    iter k 433614610 ≠ iter k 3902531489 ∧
    iter k 27534847762 ≠ iter k 247813629857 ∧
    iter k 23979711819538 ≠ iter k 215817406375841 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ91

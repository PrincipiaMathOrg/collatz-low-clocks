set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3786.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3786, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3786 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3786.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3786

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










/-- Cell 0 at j = 3786: u = 0 + 3786*2 = 7572, B = 4361554, arrivals 73/100. -/
theorem cell0_arrivals :
    iter 73 4361554 = 1 ∧ iter 100 39253985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4361554 ↔ P 39253985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4361554 ≠ iter k 39253985 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3786: u = 1 + 3786*4 = 15145, B = 8723602, arrivals 139/139. -/
theorem cell1_arrivals :
    iter 139 8723602 = 1 ∧ iter 139 78512417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8723602 ↔ P 78512417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 34, value 65576. -/
theorem cell1_meet : iter 34 8723602 = iter 34 78512417 := by
  decide +kernel
/-- Cell 2 at j = 3786: u = 7 + 3786*8 = 30295, B = 17450002, arrivals 113/140. -/
theorem cell2_arrivals :
    iter 113 17450002 = 1 ∧ iter 140 157050017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17450002 ↔ P 157050017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17450002 ≠ iter k 157050017 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3786: u = 11 + 3786*16 = 60587, B = 34898194, arrivals 152/225. -/
theorem cell3_arrivals :
    iter 152 34898194 = 1 ∧ iter 225 314083745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34898194 ↔ P 314083745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34898194 ≠ iter k 314083745 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3786: u = 19 + 3786*32 = 121171, B = 69794578, arrivals 115/104. -/
theorem cell4_arrivals :
    iter 115 69794578 = 1 ∧ iter 104 628151201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69794578 ↔ P 628151201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 69794578 ≠ iter k 628151201 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3786: u = 3 + 3786*64 = 242307, B = 139568914, arrivals 78/105. -/
theorem cell5_arrivals :
    iter 78 139568914 = 1 ∧ iter 105 1256120225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139568914 ↔ P 1256120225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 139568914 ≠ iter k 1256120225 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3786: u = 99 + 3786*128 = 484707, B = 279191314, arrivals 182/182. -/
theorem cell6_arrivals :
    iter 182 279191314 = 1 ∧ iter 182 2512721825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279191314 ↔ P 2512721825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 2098667. -/
theorem cell6_meet : iter 34 279191314 = iter 34 2512721825 := by
  decide +kernel
/-- Cell 7 at j = 3786: u = 35 + 3786*256 = 969251, B = 558288658, arrivals 80/107. -/
theorem cell7_arrivals :
    iter 80 558288658 = 1 ∧ iter 107 5024597921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558288658 ↔ P 5024597921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 558288658 ≠ iter k 5024597921 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3786: u = 419 + 3786*512 = 1938851, B = 1116778258, arrivals 157/146. -/
theorem cell8_arrivals :
    iter 157 1116778258 = 1 ∧ iter 146 10051004321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1116778258 ↔ P 10051004321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1116778258 ≠ iter k 10051004321 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3786: u = 675 + 3786*1024 = 3877539, B = 2233462546, arrivals 185/109. -/
theorem cell9_arrivals :
    iter 185 2233462546 = 1 ∧ iter 109 20101162913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2233462546 ↔ P 20101162913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 184, value 2. -/
theorem cell9_meet : iter 184 2233462546 = iter 184 20101162913 := by
  decide +kernel
/-- Cell 10 at j = 3786: u = 163 + 3786*2048 = 7753891, B = 4466241298, arrivals 148/148. -/
theorem cell10_arrivals :
    iter 148 4466241298 = 1 ∧ iter 148 40196171681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4466241298 ↔ P 40196171681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 52, value 68061080. -/
theorem cell10_meet : iter 52 4466241298 = iter 52 40196171681 := by
  decide +kernel
/-- Cell 11 at j = 3786: u = 1187 + 3786*4096 = 15508643, B = 8932978450, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 8932978450 = 1 ∧ iter 130 80396806049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8932978450 ↔ P 80396806049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 45, value 2655785. -/
theorem cell11_meet : iter 45 8932978450 = iter 45 80396806049 := by
  decide +kernel
/-- Cell 12 at j = 3786: u = 7331 + 3786*8192 = 31022243, B = 17868812050, arrivals 85/161. -/
theorem cell12_arrivals :
    iter 85 17868812050 = 1 ∧ iter 161 160819308449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17868812050 ↔ P 160819308449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 160, value 2. -/
theorem cell12_meet : iter 160 17868812050 = iter 160 160819308449 := by
  decide +kernel
/-- Cell 13 at j = 3786: u = 3235 + 3786*16384 = 62033059, B = 35731042066, arrivals 189/216. -/
theorem cell13_arrivals :
    iter 189 35731042066 = 1 ∧ iter 216 321579378593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35731042066 ↔ P 321579378593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35731042066 ≠ iter k 321579378593 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3786: u = 11427 + 3786*32768 = 124071075, B = 71464939282, arrivals 163/163. -/
theorem cell14_arrivals :
    iter 163 71464939282 = 1 ∧ iter 163 643184453537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71464939282 ↔ P 643184453537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 129, value 29207. -/
theorem cell14_meet : iter 129 71464939282 = iter 129 643184453537 := by
  decide +kernel
/-- Cell 16 at j = 3786: u = 27811 + 3786*131072 = 496266403, B = 285849448210, arrivals 135/238. -/
theorem cell16_arrivals :
    iter 135 285849448210 = 1 ∧ iter 238 2572645033889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285849448210 ↔ P 2572645033889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 285849448210 ≠ iter k 2572645033889 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3786: u = 224419 + 3786*262144 = 992701603, B = 571796123410, arrivals 117/136. -/
theorem cell17_arrivals :
    iter 117 571796123410 = 1 ∧ iter 136 5146165110689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571796123410 ↔ P 5146165110689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 571796123410 ≠ iter k 5146165110689 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3786: u = 93347 + 3786*524288 = 1985047715, B = 1143387483922, arrivals 175/240. -/
theorem cell18_arrivals :
    iter 175 1143387483922 = 1 ∧ iter 240 10290487355297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1143387483922 ↔ P 10290487355297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1143387483922 ≠ iter k 10290487355297 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3786: u = 409824419 + 3786*452984832 = 1715410398371, B = 988076389461778, arrivals 291/245. -/
theorem cell28_arrivals :
    iter 291 988076389461778 = 1 ∧ iter 245 8892687505156001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 988076389461778 ↔ P 8892687505156001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 290, value 2. -/
theorem cell28_meet : iter 290 988076389461778 = iter 290 8892687505156001 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 3786: [0, 2, 3, 4, 5, 7, 8, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4361554 ≠ iter k 39253985 ∧
    iter k 17450002 ≠ iter k 157050017 ∧
    iter k 34898194 ≠ iter k 314083745 ∧
    iter k 69794578 ≠ iter k 628151201 ∧
    iter k 139568914 ≠ iter k 1256120225 ∧
    iter k 558288658 ≠ iter k 5024597921 ∧
    iter k 1116778258 ≠ iter k 10051004321 ∧
    iter k 35731042066 ≠ iter k 321579378593 ∧
    iter k 285849448210 ≠ iter k 2572645033889 ∧
    iter k 571796123410 ≠ iter k 5146165110689 ∧
    iter k 1143387483922 ≠ iter k 10290487355297 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3786

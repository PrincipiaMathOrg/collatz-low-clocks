set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1074.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1074, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1074 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1074.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1074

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










/-- Cell 0 at j = 1074: u = 0 + 1074*2 = 2148, B = 1237330, arrivals 198/95. -/
theorem cell0_arrivals :
    iter 198 1237330 = 1 ∧ iter 95 11135969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1237330 ↔ P 11135969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1237330 ≠ iter k 11135969 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1074: u = 1 + 1074*4 = 4297, B = 2475154, arrivals 61/153. -/
theorem cell1_arrivals :
    iter 61 2475154 = 1 ∧ iter 153 22276385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2475154 ↔ P 22276385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 152, value 2. -/
theorem cell1_meet : iter 152 2475154 = iter 152 22276385 := by
  decide +kernel
/-- Cell 2 at j = 1074: u = 7 + 1074*8 = 8599, B = 4953106, arrivals 59/200. -/
theorem cell2_arrivals :
    iter 59 4953106 = 1 ∧ iter 200 44577953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4953106 ↔ P 44577953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4953106 ≠ iter k 44577953 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1074: u = 11 + 1074*16 = 17195, B = 9904402, arrivals 182/182. -/
theorem cell3_arrivals :
    iter 182 9904402 = 1 ∧ iter 182 89139617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9904402 ↔ P 89139617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 106, value 15527. -/
theorem cell3_meet : iter 106 9904402 = iter 106 89139617 := by
  decide +kernel
/-- Cell 4 at j = 1074: u = 19 + 1074*32 = 34387, B = 19806994, arrivals 83/145. -/
theorem cell4_arrivals :
    iter 83 19806994 = 1 ∧ iter 145 178262945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19806994 ↔ P 178262945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 19806994 = iter 144 178262945 := by
  decide +kernel
/-- Cell 5 at j = 1074: u = 3 + 1074*64 = 68739, B = 39593746, arrivals 203/127. -/
theorem cell5_arrivals :
    iter 203 39593746 = 1 ∧ iter 127 356343713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39593746 ↔ P 356343713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 202, value 2. -/
theorem cell5_meet : iter 202 39593746 = iter 202 356343713 := by
  decide +kernel
/-- Cell 6 at j = 1074: u = 99 + 1074*128 = 137571, B = 79240978, arrivals 112/85. -/
theorem cell6_arrivals :
    iter 112 79240978 = 1 ∧ iter 85 713168801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79240978 ↔ P 713168801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 79240978 ≠ iter k 713168801 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1074: u = 35 + 1074*256 = 274979, B = 158387986, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 158387986 = 1 ∧ iter 132 1425491873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158387986 ↔ P 1425491873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 43, value 62786. -/
theorem cell7_meet : iter 43 158387986 = iter 43 1425491873 := by
  decide +kernel
/-- Cell 8 at j = 1074: u = 419 + 1074*512 = 550307, B = 316976914, arrivals 160/160. -/
theorem cell8_arrivals :
    iter 160 316976914 = 1 ∧ iter 160 2852792225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316976914 ↔ P 2852792225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 53550254. -/
theorem cell8_meet : iter 20 316976914 = iter 20 2852792225 := by
  decide +kernel
/-- Cell 9 at j = 1074: u = 675 + 1074*1024 = 1100451, B = 633859858, arrivals 104/161. -/
theorem cell9_arrivals :
    iter 104 633859858 = 1 ∧ iter 161 5704738721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 633859858 ↔ P 5704738721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 633859858 ≠ iter k 5704738721 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1074: u = 163 + 1074*2048 = 2199715, B = 1267035922, arrivals 208/132. -/
theorem cell10_arrivals :
    iter 208 1267035922 = 1 ∧ iter 132 11403323297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1267035922 ↔ P 11403323297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 207, value 2. -/
theorem cell10_meet : iter 207 1267035922 = iter 207 11403323297 := by
  decide +kernel
/-- Cell 11 at j = 1074: u = 1187 + 1074*4096 = 4400291, B = 2534567698, arrivals 136/136. -/
theorem cell11_arrivals :
    iter 136 2534567698 = 1 ∧ iter 136 22811109281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2534567698 ↔ P 22811109281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 52, value 4291589. -/
theorem cell11_meet : iter 52 2534567698 = iter 52 22811109281 := by
  decide +kernel
/-- Cell 12 at j = 1074: u = 7331 + 1074*8192 = 8805539, B = 5071990546, arrivals 164/107. -/
theorem cell12_arrivals :
    iter 164 5071990546 = 1 ∧ iter 107 45647914913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5071990546 ↔ P 45647914913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5071990546 ≠ iter k 45647914913 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1074: u = 3235 + 1074*16384 = 17599651, B = 10137399058, arrivals 154/108. -/
theorem cell13_arrivals :
    iter 154 10137399058 = 1 ∧ iter 108 91236591521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10137399058 ↔ P 91236591521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 10137399058 = iter 153 91236591521 := by
  decide +kernel
/-- Cell 14 at j = 1074: u = 11427 + 1074*32768 = 35204259, B = 20277653266, arrivals 93/139. -/
theorem cell14_arrivals :
    iter 93 20277653266 = 1 ∧ iter 139 182498879393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20277653266 ↔ P 182498879393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 138, value 2. -/
theorem cell14_meet : iter 138 20277653266 = iter 138 182498879393 := by
  decide +kernel
/-- Cell 16 at j = 1074: u = 27811 + 1074*131072 = 140799139, B = 81100304146, arrivals 214/157. -/
theorem cell16_arrivals :
    iter 214 81100304146 = 1 ∧ iter 157 729902737313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81100304146 ↔ P 729902737313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 81100304146 ≠ iter k 729902737313 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1074: u = 224419 + 1074*262144 = 281767075, B = 162297835282, arrivals 169/150. -/
theorem cell17_arrivals :
    iter 169 162297835282 = 1 ∧ iter 150 1460680517537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162297835282 ↔ P 1460680517537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 162297835282 ≠ iter k 1460680517537 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1074: u = 93347 + 1074*524288 = 563178659, B = 324390907666, arrivals 159/216. -/
theorem cell18_arrivals :
    iter 159 324390907666 = 1 ∧ iter 216 2919518168993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324390907666 ↔ P 2919518168993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 324390907666 ≠ iter k 2919518168993 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1074: u = 409824419 + 1074*452984832 = 486915533987, B = 280463347576594, arrivals 221/221. -/
theorem cell28_arrivals :
    iter 221 280463347576594 = 1 ∧ iter 221 2524170128189345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280463347576594 ↔ P 2524170128189345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 59360866166. -/
theorem cell28_meet : iter 55 280463347576594 = iter 55 2524170128189345 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1074: [0, 2, 6, 9, 12, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1237330 ≠ iter k 11135969 ∧
    iter k 4953106 ≠ iter k 44577953 ∧
    iter k 79240978 ≠ iter k 713168801 ∧
    iter k 633859858 ≠ iter k 5704738721 ∧
    iter k 5071990546 ≠ iter k 45647914913 ∧
    iter k 81100304146 ≠ iter k 729902737313 ∧
    iter k 162297835282 ≠ iter k 1460680517537 ∧
    iter k 324390907666 ≠ iter k 2919518168993 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1074

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1777.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1777, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1777 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1777.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1777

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










/-- Cell 0 at j = 1777: u = 0 + 1777*2 = 3554, B = 2047186, arrivals 110/110. -/
theorem cell0_arrivals :
    iter 110 2047186 = 1 ∧ iter 110 18424673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2047186 ↔ P 18424673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 30, value 738659. -/
theorem cell0_meet : iter 30 2047186 = iter 30 18424673 := by
  decide +kernel
/-- Cell 1 at j = 1777: u = 1 + 1777*4 = 7109, B = 4094866, arrivals 130/73. -/
theorem cell1_arrivals :
    iter 130 4094866 = 1 ∧ iter 73 36853793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4094866 ↔ P 36853793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4094866 ≠ iter k 36853793 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1777: u = 7 + 1777*8 = 14223, B = 8192530, arrivals 169/169. -/
theorem cell2_arrivals :
    iter 169 8192530 = 1 ∧ iter 169 73732769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8192530 ↔ P 73732769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 48, value 24662. -/
theorem cell2_meet : iter 48 8192530 = iter 48 73732769 := by
  decide +kernel
/-- Cell 3 at j = 1777: u = 11 + 1777*16 = 28443, B = 16383250, arrivals 170/197. -/
theorem cell3_arrivals :
    iter 170 16383250 = 1 ∧ iter 197 147449249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16383250 ↔ P 147449249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16383250 ≠ iter k 147449249 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1777: u = 19 + 1777*32 = 56883, B = 32764690, arrivals 106/128. -/
theorem cell4_arrivals :
    iter 106 32764690 = 1 ∧ iter 128 294882209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32764690 ↔ P 294882209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 127, value 2. -/
theorem cell4_meet : iter 127 32764690 = iter 127 294882209 := by
  decide +kernel
/-- Cell 5 at j = 1777: u = 3 + 1777*64 = 113731, B = 65509138, arrivals 115/199. -/
theorem cell5_arrivals :
    iter 115 65509138 = 1 ∧ iter 199 589582241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65509138 ↔ P 589582241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 198, value 2. -/
theorem cell5_meet : iter 198 65509138 = iter 198 589582241 := by
  decide +kernel
/-- Cell 6 at j = 1777: u = 99 + 1777*128 = 227555, B = 131071762, arrivals 81/200. -/
theorem cell6_arrivals :
    iter 81 131071762 = 1 ∧ iter 200 1179645857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131071762 ↔ P 1179645857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 131071762 ≠ iter k 1179645857 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1777: u = 35 + 1777*256 = 454947, B = 262049554, arrivals 117/117. -/
theorem cell7_arrivals :
    iter 117 262049554 = 1 ∧ iter 117 2358445985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262049554 ↔ P 2358445985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 39351818. -/
theorem cell7_meet : iter 17 262049554 = iter 17 2358445985 := by
  decide +kernel
/-- Cell 8 at j = 1777: u = 419 + 1777*512 = 910243, B = 524300050, arrivals 132/132. -/
theorem cell8_arrivals :
    iter 132 524300050 = 1 ∧ iter 132 4718700449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524300050 ↔ P 4718700449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 44287769. -/
theorem cell8_meet : iter 21 524300050 = iter 21 4718700449 := by
  decide +kernel
/-- Cell 9 at j = 1777: u = 675 + 1777*1024 = 1820323, B = 1048506130, arrivals 176/176. -/
theorem cell9_arrivals :
    iter 176 1048506130 = 1 ∧ iter 176 9436555169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1048506130 ↔ P 9436555169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 44283800. -/
theorem cell9_meet : iter 22 1048506130 = iter 22 9436555169 := by
  decide +kernel
/-- Cell 10 at j = 1777: u = 163 + 1777*2048 = 3639459, B = 2096328466, arrivals 139/196. -/
theorem cell10_arrivals :
    iter 139 2096328466 = 1 ∧ iter 196 18866956193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2096328466 ↔ P 18866956193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2096328466 ≠ iter k 18866956193 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1777: u = 1187 + 1777*4096 = 7279779, B = 4193152786, arrivals 159/167. -/
theorem cell11_arrivals :
    iter 159 4193152786 = 1 ∧ iter 167 37738375073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4193152786 ↔ P 37738375073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 166, value 2. -/
theorem cell11_meet : iter 166 4193152786 = iter 166 37738375073 := by
  decide +kernel
/-- Cell 12 at j = 1777: u = 7331 + 1777*8192 = 14564515, B = 8389160722, arrivals 87/225. -/
theorem cell12_arrivals :
    iter 87 8389160722 = 1 ∧ iter 225 75502446497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8389160722 ↔ P 75502446497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 224, value 2. -/
theorem cell12_meet : iter 224 8389160722 = iter 224 75502446497 := by
  decide +kernel
/-- Cell 13 at j = 1777: u = 3235 + 1777*16384 = 29117603, B = 16771739410, arrivals 88/88. -/
theorem cell13_arrivals :
    iter 88 16771739410 = 1 ∧ iter 88 150945654689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16771739410 ↔ P 150945654689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 48, value 5609540. -/
theorem cell13_meet : iter 48 16771739410 = iter 48 150945654689 := by
  decide +kernel
/-- Cell 14 at j = 1777: u = 11427 + 1777*32768 = 58240163, B = 33546333970, arrivals 143/162. -/
theorem cell14_arrivals :
    iter 143 33546333970 = 1 ∧ iter 162 301917005729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33546333970 ↔ P 301917005729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 33546333970 ≠ iter k 301917005729 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1777: u = 27811 + 1777*131072 = 232942755, B = 134175026962, arrivals 126/91. -/
theorem cell16_arrivals :
    iter 126 134175026962 = 1 ∧ iter 91 1207575242657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134175026962 ↔ P 1207575242657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 134175026962 ≠ iter k 1207575242657 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1777: u = 224419 + 1777*262144 = 466054307, B = 268447280914, arrivals 184/165. -/
theorem cell17_arrivals :
    iter 184 268447280914 = 1 ∧ iter 165 2416025528225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268447280914 ↔ P 2416025528225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 268447280914 ≠ iter k 2416025528225 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1777: u = 93347 + 1777*524288 = 931753123, B = 536689798930, arrivals 212/212. -/
theorem cell18_arrivals :
    iter 212 536689798930 = 1 ∧ iter 212 4830208190369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536689798930 ↔ P 4830208190369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 46, value 718013153. -/
theorem cell18_meet : iter 46 536689798930 = iter 46 4830208190369 := by
  decide +kernel
/-- Cell 28 at j = 1777: u = 409824419 + 1777*452984832 = 805363870883, B = 463889589628690, arrivals 171/190. -/
theorem cell28_arrivals :
    iter 171 463889589628690 = 1 ∧ iter 190 4175006306658209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463889589628690 ↔ P 4175006306658209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 463889589628690 ≠ iter k 4175006306658209 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1777: [1, 3, 6, 10, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4094866 ≠ iter k 36853793 ∧
    iter k 16383250 ≠ iter k 147449249 ∧
    iter k 131071762 ≠ iter k 1179645857 ∧
    iter k 2096328466 ≠ iter k 18866956193 ∧
    iter k 33546333970 ≠ iter k 301917005729 ∧
    iter k 134175026962 ≠ iter k 1207575242657 ∧
    iter k 268447280914 ≠ iter k 2416025528225 ∧
    iter k 463889589628690 ≠ iter k 4175006306658209 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1777

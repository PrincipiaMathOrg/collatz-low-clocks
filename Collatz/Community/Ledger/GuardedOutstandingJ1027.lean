set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1027.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1027, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1027 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1027.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1027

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










/-- Cell 0 at j = 1027: u = 0 + 1027*2 = 2054, B = 1183186, arrivals 152/163. -/
theorem cell0_arrivals :
    iter 152 1183186 = 1 ∧ iter 163 10648673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1183186 ↔ P 10648673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1183186 ≠ iter k 10648673 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1027: u = 1 + 1027*4 = 4109, B = 2366866, arrivals 153/107. -/
theorem cell1_arrivals :
    iter 153 2366866 = 1 ∧ iter 107 21301793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2366866 ↔ P 21301793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 152, value 2. -/
theorem cell1_meet : iter 152 2366866 = iter 152 21301793 := by
  decide +kernel
/-- Cell 2 at j = 1027: u = 7 + 1027*8 = 8223, B = 4736530, arrivals 154/127. -/
theorem cell2_arrivals :
    iter 154 4736530 = 1 ∧ iter 127 42628769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4736530 ↔ P 42628769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4736530 ≠ iter k 42628769 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1027: u = 11 + 1027*16 = 16443, B = 9471250, arrivals 147/147. -/
theorem cell3_arrivals :
    iter 147 9471250 = 1 ∧ iter 147 85241249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9471250 ↔ P 85241249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 38, value 120143. -/
theorem cell3_meet : iter 38 9471250 = iter 38 85241249 := by
  decide +kernel
/-- Cell 4 at j = 1027: u = 19 + 1027*32 = 32883, B = 18940690, arrivals 148/118. -/
theorem cell4_arrivals :
    iter 148 18940690 = 1 ∧ iter 118 170466209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18940690 ↔ P 170466209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 18940690 = iter 147 170466209 := by
  decide +kernel
/-- Cell 5 at j = 1027: u = 3 + 1027*64 = 65731, B = 37861138, arrivals 73/119. -/
theorem cell5_arrivals :
    iter 73 37861138 = 1 ∧ iter 119 340750241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37861138 ↔ P 340750241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 118, value 2. -/
theorem cell5_meet : iter 118 37861138 = iter 118 340750241 := by
  decide +kernel
/-- Cell 6 at j = 1027: u = 99 + 1027*128 = 131555, B = 75775762, arrivals 104/172. -/
theorem cell6_arrivals :
    iter 104 75775762 = 1 ∧ iter 172 681981857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75775762 ↔ P 681981857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 171, value 2. -/
theorem cell6_meet : iter 171 75775762 = iter 171 681981857 := by
  decide +kernel
/-- Cell 7 at j = 1027: u = 35 + 1027*256 = 262947, B = 151457554, arrivals 170/140. -/
theorem cell7_arrivals :
    iter 170 151457554 = 1 ∧ iter 140 1363117985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151457554 ↔ P 1363117985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 169, value 2. -/
theorem cell7_meet : iter 169 151457554 = iter 169 1363117985 := by
  decide +kernel
/-- Cell 8 at j = 1027: u = 419 + 1027*512 = 526243, B = 303116050, arrivals 90/141. -/
theorem cell8_arrivals :
    iter 90 303116050 = 1 ∧ iter 141 2728044449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303116050 ↔ P 2728044449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 303116050 ≠ iter k 2728044449 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1027: u = 675 + 1027*1024 = 1052323, B = 606138130, arrivals 91/153. -/
theorem cell9_arrivals :
    iter 91 606138130 = 1 ∧ iter 153 5455243169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606138130 ↔ P 5455243169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 152, value 2. -/
theorem cell9_meet : iter 152 606138130 = iter 152 5455243169 := by
  decide +kernel
/-- Cell 10 at j = 1027: u = 163 + 1027*2048 = 2103459, B = 1211592466, arrivals 108/192. -/
theorem cell10_arrivals :
    iter 108 1211592466 = 1 ∧ iter 192 10904332193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1211592466 ↔ P 10904332193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 191, value 2. -/
theorem cell10_meet : iter 191 1211592466 = iter 191 10904332193 := by
  decide +kernel
/-- Cell 11 at j = 1027: u = 1187 + 1027*4096 = 4207779, B = 2423680786, arrivals 93/93. -/
theorem cell11_arrivals :
    iter 93 2423680786 = 1 ∧ iter 93 21813127073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2423680786 ↔ P 21813127073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 47, value 14591402. -/
theorem cell11_meet : iter 47 2423680786 = iter 47 21813127073 := by
  decide +kernel
/-- Cell 12 at j = 1027: u = 7331 + 1027*8192 = 8420515, B = 4850216722, arrivals 110/110. -/
theorem cell12_arrivals :
    iter 110 4850216722 = 1 ∧ iter 110 43651950497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4850216722 ↔ P 43651950497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 56, value 4619531. -/
theorem cell12_meet : iter 56 4850216722 = iter 56 43651950497 := by
  decide +kernel
/-- Cell 13 at j = 1027: u = 3235 + 1027*16384 = 16829603, B = 9693851410, arrivals 138/146. -/
theorem cell13_arrivals :
    iter 138 9693851410 = 1 ∧ iter 146 87244662689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9693851410 ↔ P 87244662689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 145, value 2. -/
theorem cell13_meet : iter 145 9693851410 = iter 145 87244662689 := by
  decide +kernel
/-- Cell 14 at j = 1027: u = 11427 + 1027*32768 = 33664163, B = 19390557970, arrivals 131/177. -/
theorem cell14_arrivals :
    iter 131 19390557970 = 1 ∧ iter 177 174515021729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19390557970 ↔ P 174515021729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 176, value 2. -/
theorem cell14_meet : iter 176 19390557970 = iter 176 174515021729 := by
  decide +kernel
/-- Cell 16 at j = 1027: u = 27811 + 1027*131072 = 134638755, B = 77551922962, arrivals 114/149. -/
theorem cell16_arrivals :
    iter 114 77551922962 = 1 ∧ iter 149 697967306657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77551922962 ↔ P 697967306657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 77551922962 ≠ iter k 697967306657 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1027: u = 224419 + 1027*262144 = 269446307, B = 155201072914, arrivals 169/169. -/
theorem cell17_arrivals :
    iter 169 155201072914 = 1 ∧ iter 169 1396809656225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155201072914 ↔ P 1396809656225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 112, value 15644. -/
theorem cell17_meet : iter 112 155201072914 = iter 112 1396809656225 := by
  decide +kernel
/-- Cell 18 at j = 1027: u = 93347 + 1027*524288 = 538537123, B = 310197382930, arrivals 151/170. -/
theorem cell18_arrivals :
    iter 151 310197382930 = 1 ∧ iter 170 2791776446369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310197382930 ↔ P 2791776446369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 310197382930 ≠ iter k 2791776446369 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1027: u = 409824419 + 1027*452984832 = 465625246883, B = 268200142204690, arrivals 278/278. -/
theorem cell28_arrivals :
    iter 278 268200142204690 = 1 ∧ iter 278 2413801279842209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268200142204690 ↔ P 2413801279842209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 150, value 12701. -/
theorem cell28_meet : iter 150 268200142204690 = iter 150 2413801279842209 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1027: [0, 2, 8, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1183186 ≠ iter k 10648673 ∧
    iter k 4736530 ≠ iter k 42628769 ∧
    iter k 303116050 ≠ iter k 2728044449 ∧
    iter k 77551922962 ≠ iter k 697967306657 ∧
    iter k 310197382930 ≠ iter k 2791776446369 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell8_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1027

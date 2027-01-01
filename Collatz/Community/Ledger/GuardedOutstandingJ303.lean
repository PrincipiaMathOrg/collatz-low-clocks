set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 303.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 303, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 303 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 303.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ303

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










/-- Cell 0 at j = 303: u = 0 + 303*2 = 606, B = 349138, arrivals 90/90. -/
theorem cell0_arrivals :
    iter 90 349138 = 1 ∧ iter 90 3142241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349138 ↔ P 3142241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 19, value 39323. -/
theorem cell0_meet : iter 19 349138 = iter 19 3142241 := by
  decide +kernel
/-- Cell 1 at j = 303: u = 1 + 303*4 = 1213, B = 698770, arrivals 53/56. -/
theorem cell1_arrivals :
    iter 53 698770 = 1 ∧ iter 56 6288929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 698770 ↔ P 6288929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 698770 ≠ iter k 6288929 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 303: u = 7 + 303*8 = 2431, B = 1400338, arrivals 157/176. -/
theorem cell2_arrivals :
    iter 157 1400338 = 1 ∧ iter 176 12603041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1400338 ↔ P 12603041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1400338 ≠ iter k 12603041 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 303: u = 11 + 303*16 = 4859, B = 2798866, arrivals 74/74. -/
theorem cell3_arrivals :
    iter 74 2798866 = 1 ∧ iter 74 25189793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2798866 ↔ P 25189793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 22, value 39404. -/
theorem cell3_meet : iter 22 2798866 = iter 22 25189793 := by
  decide +kernel
/-- Cell 4 at j = 303: u = 19 + 303*32 = 9715, B = 5595922, arrivals 94/113. -/
theorem cell4_arrivals :
    iter 94 5595922 = 1 ∧ iter 113 50363297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5595922 ↔ P 50363297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 5595922 ≠ iter k 50363297 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 303: u = 3 + 303*64 = 19395, B = 11171602, arrivals 122/114. -/
theorem cell5_arrivals :
    iter 122 11171602 = 1 ∧ iter 114 100544417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11171602 ↔ P 100544417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 121, value 2. -/
theorem cell5_meet : iter 121 11171602 = iter 121 100544417 := by
  decide +kernel
/-- Cell 6 at j = 303: u = 99 + 303*128 = 38883, B = 22396690, arrivals 153/153. -/
theorem cell6_arrivals :
    iter 153 22396690 = 1 ∧ iter 153 201570209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22396690 ↔ P 201570209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 44, value 39953. -/
theorem cell6_meet : iter 44 22396690 = iter 44 201570209 := by
  decide +kernel
/-- Cell 7 at j = 303: u = 35 + 303*256 = 77603, B = 44699410, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 44699410 = 1 ∧ iter 124 402294689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44699410 ↔ P 402294689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 10068725. -/
theorem cell7_meet : iter 18 44699410 = iter 18 402294689 := by
  decide +kernel
/-- Cell 8 at j = 303: u = 419 + 303*512 = 155555, B = 89599762, arrivals 155/155. -/
theorem cell8_arrivals :
    iter 155 89599762 = 1 ∧ iter 155 806397857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89599762 ↔ P 806397857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 55, value 18965. -/
theorem cell8_meet : iter 55 89599762 = iter 55 806397857 := by
  decide +kernel
/-- Cell 9 at j = 303: u = 675 + 303*1024 = 310947, B = 179105554, arrivals 80/99. -/
theorem cell9_arrivals :
    iter 80 179105554 = 1 ∧ iter 99 1611949985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179105554 ↔ P 1611949985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 179105554 ≠ iter k 1611949985 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 303: u = 163 + 303*2048 = 620707, B = 357527314, arrivals 100/195. -/
theorem cell10_arrivals :
    iter 100 357527314 = 1 ∧ iter 195 3217745825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357527314 ↔ P 3217745825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 357527314 ≠ iter k 3217745825 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 303: u = 1187 + 303*4096 = 1242275, B = 715550482, arrivals 101/128. -/
theorem cell11_arrivals :
    iter 101 715550482 = 1 ∧ iter 128 6439954337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 715550482 ↔ P 6439954337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 715550482 ≠ iter k 6439954337 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 303: u = 7331 + 303*8192 = 2489507, B = 1433956114, arrivals 167/205. -/
theorem cell12_arrivals :
    iter 167 1433956114 = 1 ∧ iter 205 12905605025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1433956114 ↔ P 12905605025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 204, value 2. -/
theorem cell12_meet : iter 204 1433956114 = iter 204 12905605025 := by
  decide +kernel
/-- Cell 13 at j = 303: u = 3235 + 303*16384 = 4967587, B = 2861330194, arrivals 114/103. -/
theorem cell13_arrivals :
    iter 114 2861330194 = 1 ∧ iter 103 25751971745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2861330194 ↔ P 25751971745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2861330194 ≠ iter k 25751971745 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 303: u = 11427 + 303*32768 = 9940131, B = 5725515538, arrivals 104/199. -/
theorem cell14_arrivals :
    iter 104 5725515538 = 1 ∧ iter 199 51529639841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5725515538 ↔ P 51529639841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 5725515538 ≠ iter k 51529639841 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 303: u = 27811 + 303*131072 = 39742627, B = 22891753234, arrivals 190/163. -/
theorem cell16_arrivals :
    iter 190 22891753234 = 1 ∧ iter 163 206025779105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22891753234 ↔ P 206025779105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 22891753234 ≠ iter k 206025779105 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 303: u = 224419 + 303*262144 = 79654051, B = 45880733458, arrivals 172/164. -/
theorem cell17_arrivals :
    iter 172 45880733458 = 1 ∧ iter 164 412926601121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45880733458 ↔ P 412926601121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 171, value 2. -/
theorem cell17_meet : iter 171 45880733458 = iter 171 412926601121 := by
  decide +kernel
/-- Cell 18 at j = 303: u = 93347 + 303*524288 = 158952611, B = 91556704018, arrivals 108/211. -/
theorem cell18_arrivals :
    iter 108 91556704018 = 1 ∧ iter 211 824010336161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91556704018 ↔ P 824010336161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 91556704018 ≠ iter k 824010336161 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 303: u = 409824419 + 303*452984832 = 137664228515, B = 79294595624722, arrivals 132/235. -/
theorem cell28_arrivals :
    iter 132 79294595624722 = 1 ∧ iter 235 713651360622497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79294595624722 ↔ P 713651360622497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 79294595624722 ≠ iter k 713651360622497 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 303: [1, 2, 4, 9, 10, 11, 13, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 698770 ≠ iter k 6288929 ∧
    iter k 1400338 ≠ iter k 12603041 ∧
    iter k 5595922 ≠ iter k 50363297 ∧
    iter k 179105554 ≠ iter k 1611949985 ∧
    iter k 357527314 ≠ iter k 3217745825 ∧
    iter k 715550482 ≠ iter k 6439954337 ∧
    iter k 2861330194 ≠ iter k 25751971745 ∧
    iter k 5725515538 ≠ iter k 51529639841 ∧
    iter k 22891753234 ≠ iter k 206025779105 ∧
    iter k 91556704018 ≠ iter k 824010336161 ∧
    iter k 79294595624722 ≠ iter k 713651360622497 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ303

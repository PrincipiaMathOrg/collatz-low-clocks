set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 902.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 902, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 902 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 902.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ902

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










/-- Cell 0 at j = 902: u = 0 + 902*2 = 1804, B = 1039186, arrivals 55/193. -/
theorem cell0_arrivals :
    iter 55 1039186 = 1 ∧ iter 193 9352673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1039186 ↔ P 9352673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 192, value 2. -/
theorem cell0_meet : iter 192 1039186 = iter 192 9352673 := by
  decide +kernel
/-- Cell 1 at j = 902: u = 1 + 902*4 = 3609, B = 2078866, arrivals 64/64. -/
theorem cell1_arrivals :
    iter 64 2078866 = 1 ∧ iter 64 18709793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2078866 ↔ P 18709793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 31, value 41672. -/
theorem cell1_meet : iter 31 2078866 = iter 31 18709793 := by
  decide +kernel
/-- Cell 2 at j = 902: u = 7 + 902*8 = 7223, B = 4160530, arrivals 65/130. -/
theorem cell2_arrivals :
    iter 65 4160530 = 1 ∧ iter 130 37444769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4160530 ↔ P 37444769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4160530 ≠ iter k 37444769 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 902: u = 11 + 902*16 = 14443, B = 8319250, arrivals 123/96. -/
theorem cell3_arrivals :
    iter 123 8319250 = 1 ∧ iter 96 74873249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8319250 ↔ P 74873249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8319250 ≠ iter k 74873249 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 902: u = 19 + 902*32 = 28883, B = 16636690, arrivals 94/162. -/
theorem cell4_arrivals :
    iter 94 16636690 = 1 ∧ iter 162 149730209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16636690 ↔ P 149730209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 161, value 2. -/
theorem cell4_meet : iter 161 16636690 = iter 161 149730209 := by
  decide +kernel
/-- Cell 5 at j = 902: u = 3 + 902*64 = 57731, B = 33253138, arrivals 125/152. -/
theorem cell5_arrivals :
    iter 125 33253138 = 1 ∧ iter 152 299278241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33253138 ↔ P 299278241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 33253138 ≠ iter k 299278241 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 902: u = 99 + 902*128 = 115555, B = 66559762, arrivals 126/99. -/
theorem cell6_arrivals :
    iter 126 66559762 = 1 ∧ iter 99 599037857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66559762 ↔ P 599037857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 66559762 ≠ iter k 599037857 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 902: u = 35 + 902*256 = 230947, B = 133025554, arrivals 200/108. -/
theorem cell7_arrivals :
    iter 200 133025554 = 1 ∧ iter 108 1197229985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133025554 ↔ P 1197229985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 199, value 2. -/
theorem cell7_meet : iter 199 133025554 = iter 199 1197229985 := by
  decide +kernel
/-- Cell 8 at j = 902: u = 419 + 902*512 = 462243, B = 266252050, arrivals 109/201. -/
theorem cell8_arrivals :
    iter 109 266252050 = 1 ∧ iter 201 2396268449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266252050 ↔ P 2396268449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 200, value 2. -/
theorem cell8_meet : iter 200 266252050 = iter 200 2396268449 := by
  decide +kernel
/-- Cell 9 at j = 902: u = 675 + 902*1024 = 924323, B = 532410130, arrivals 129/137. -/
theorem cell9_arrivals :
    iter 129 532410130 = 1 ∧ iter 137 4791691169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532410130 ↔ P 4791691169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 136, value 2. -/
theorem cell9_meet : iter 136 532410130 = iter 136 4791691169 := by
  decide +kernel
/-- Cell 10 at j = 902: u = 163 + 902*2048 = 1847459, B = 1064136466, arrivals 138/157. -/
theorem cell10_arrivals :
    iter 138 1064136466 = 1 ∧ iter 157 9577228193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1064136466 ↔ P 9577228193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1064136466 ≠ iter k 9577228193 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 902: u = 1187 + 902*4096 = 3695779, B = 2128768786, arrivals 115/115. -/
theorem cell11_arrivals :
    iter 115 2128768786 = 1 ∧ iter 115 19158919073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2128768786 ↔ P 19158919073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 90, value 1694. -/
theorem cell11_meet : iter 90 2128768786 = iter 90 19158919073 := by
  decide +kernel
/-- Cell 12 at j = 902: u = 7331 + 902*8192 = 7396515, B = 4260392722, arrivals 132/140. -/
theorem cell12_arrivals :
    iter 132 4260392722 = 1 ∧ iter 140 38343534497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4260392722 ↔ P 38343534497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 139, value 2. -/
theorem cell12_meet : iter 139 4260392722 = iter 139 38343534497 := by
  decide +kernel
/-- Cell 13 at j = 902: u = 3235 + 902*16384 = 14781603, B = 8514203410, arrivals 117/133. -/
theorem cell13_arrivals :
    iter 117 8514203410 = 1 ∧ iter 133 76627830689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8514203410 ↔ P 76627830689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 132, value 2. -/
theorem cell13_meet : iter 132 8514203410 = iter 132 76627830689 := by
  decide +kernel
/-- Cell 14 at j = 902: u = 11427 + 902*32768 = 29568163, B = 17031261970, arrivals 123/218. -/
theorem cell14_arrivals :
    iter 123 17031261970 = 1 ∧ iter 218 153281357729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17031261970 ↔ P 153281357729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 17031261970 ≠ iter k 153281357729 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 902: u = 27811 + 902*131072 = 118254755, B = 68114738962, arrivals 120/209. -/
theorem cell16_arrivals :
    iter 120 68114738962 = 1 ∧ iter 209 613032650657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68114738962 ↔ P 613032650657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 68114738962 ≠ iter k 613032650657 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 902: u = 224419 + 902*262144 = 236678307, B = 136326704914, arrivals 153/210. -/
theorem cell17_arrivals :
    iter 153 136326704914 = 1 ∧ iter 210 1226940344225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136326704914 ↔ P 1226940344225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 136326704914 ≠ iter k 1226940344225 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 902: u = 93347 + 902*524288 = 473001123, B = 272448646930, arrivals 154/154. -/
theorem cell18_arrivals :
    iter 154 272448646930 = 1 ∧ iter 154 2452037822369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272448646930 ↔ P 2452037822369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 76, value 180407. -/
theorem cell18_meet : iter 76 272448646930 = iter 76 2452037822369 := by
  decide +kernel
/-- Cell 28 at j = 902: u = 409824419 + 902*452984832 = 409002142883, B = 235585234300690, arrivals 243/181. -/
theorem cell28_arrivals :
    iter 243 235585234300690 = 1 ∧ iter 181 2120267108706209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235585234300690 ↔ P 2120267108706209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 242, value 2. -/
theorem cell28_meet : iter 242 235585234300690 = iter 242 2120267108706209 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 902: [2, 3, 5, 6, 10, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4160530 ≠ iter k 37444769 ∧
    iter k 8319250 ≠ iter k 74873249 ∧
    iter k 33253138 ≠ iter k 299278241 ∧
    iter k 66559762 ≠ iter k 599037857 ∧
    iter k 1064136466 ≠ iter k 9577228193 ∧
    iter k 17031261970 ≠ iter k 153281357729 ∧
    iter k 68114738962 ≠ iter k 613032650657 ∧
    iter k 136326704914 ≠ iter k 1226940344225 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ902

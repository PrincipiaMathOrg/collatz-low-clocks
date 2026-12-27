set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1387.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1387, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1387 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1387.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1387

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










/-- Cell 0 at j = 1387: u = 0 + 1387*2 = 2774, B = 1597906, arrivals 97/65. -/
theorem cell0_arrivals :
    iter 97 1597906 = 1 ∧ iter 65 14381153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1597906 ↔ P 14381153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 96, value 2. -/
theorem cell0_meet : iter 96 1597906 = iter 96 14381153 := by
  decide +kernel
/-- Cell 1 at j = 1387: u = 1 + 1387*4 = 5549, B = 3196306, arrivals 66/98. -/
theorem cell1_arrivals :
    iter 66 3196306 = 1 ∧ iter 98 28766753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3196306 ↔ P 28766753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 97, value 2. -/
theorem cell1_meet : iter 97 3196306 = iter 97 28766753 := by
  decide +kernel
/-- Cell 2 at j = 1387: u = 7 + 1387*8 = 11103, B = 6395410, arrivals 91/99. -/
theorem cell2_arrivals :
    iter 91 6395410 = 1 ∧ iter 99 57558689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6395410 ↔ P 57558689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 98, value 2. -/
theorem cell2_meet : iter 98 6395410 = iter 98 57558689 := by
  decide +kernel
/-- Cell 3 at j = 1387: u = 11 + 1387*16 = 22203, B = 12789010, arrivals 73/84. -/
theorem cell3_arrivals :
    iter 73 12789010 = 1 ∧ iter 84 115101089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12789010 ↔ P 115101089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12789010 ≠ iter k 115101089 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1387: u = 19 + 1387*32 = 44403, B = 25576210, arrivals 101/112. -/
theorem cell4_arrivals :
    iter 101 25576210 = 1 ∧ iter 112 230185889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25576210 ↔ P 230185889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 25576210 ≠ iter k 230185889 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1387: u = 3 + 1387*64 = 88771, B = 51132178, arrivals 159/197. -/
theorem cell5_arrivals :
    iter 159 51132178 = 1 ∧ iter 197 460189601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51132178 ↔ P 460189601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 196, value 2. -/
theorem cell5_meet : iter 196 51132178 = iter 196 460189601 := by
  decide +kernel
/-- Cell 6 at j = 1387: u = 99 + 1387*128 = 177635, B = 102317842, arrivals 160/160. -/
theorem cell6_arrivals :
    iter 160 102317842 = 1 ∧ iter 160 920860577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102317842 ↔ P 920860577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 3076472. -/
theorem cell6_meet : iter 32 102317842 = iter 32 920860577 := by
  decide +kernel
/-- Cell 7 at j = 1387: u = 35 + 1387*256 = 355107, B = 204541714, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 204541714 = 1 ∧ iter 172 1840875425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204541714 ↔ P 1840875425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 103666169. -/
theorem cell7_meet : iter 20 204541714 = iter 20 1840875425 := by
  decide +kernel
/-- Cell 8 at j = 1387: u = 419 + 1387*512 = 710563, B = 409284370, arrivals 89/89. -/
theorem cell8_arrivals :
    iter 89 409284370 = 1 ∧ iter 89 3683559329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409284370 ↔ P 3683559329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 4861739. -/
theorem cell8_meet : iter 27 409284370 = iter 27 3683559329 := by
  decide +kernel
/-- Cell 9 at j = 1387: u = 675 + 1387*1024 = 1420963, B = 818474770, arrivals 155/155. -/
theorem cell9_arrivals :
    iter 155 818474770 = 1 ∧ iter 155 7366272929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 818474770 ↔ P 7366272929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 38, value 3460745. -/
theorem cell9_meet : iter 38 818474770 = iter 38 7366272929 := by
  decide +kernel
/-- Cell 10 at j = 1387: u = 163 + 1387*2048 = 2840739, B = 1636265746, arrivals 164/164. -/
theorem cell10_arrivals :
    iter 164 1636265746 = 1 ∧ iter 164 14726391713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1636265746 ↔ P 14726391713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 80, value 1829. -/
theorem cell10_meet : iter 80 1636265746 = iter 80 14726391713 := by
  decide +kernel
/-- Cell 11 at j = 1387: u = 1187 + 1387*4096 = 5682339, B = 3273027346, arrivals 230/108. -/
theorem cell11_arrivals :
    iter 230 3273027346 = 1 ∧ iter 108 29457246113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3273027346 ↔ P 29457246113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 229, value 2. -/
theorem cell11_meet : iter 229 3273027346 = iter 229 29457246113 := by
  decide +kernel
/-- Cell 12 at j = 1387: u = 7331 + 1387*8192 = 11369635, B = 6548909842, arrivals 158/161. -/
theorem cell12_arrivals :
    iter 158 6548909842 = 1 ∧ iter 161 58940188577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6548909842 ↔ P 58940188577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6548909842 ≠ iter k 58940188577 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1387: u = 3235 + 1387*16384 = 22727843, B = 13091237650, arrivals 251/251. -/
theorem cell13_arrivals :
    iter 251 13091237650 = 1 ∧ iter 251 117821138849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13091237650 ↔ P 117821138849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 44, value 210170153. -/
theorem cell13_meet : iter 44 13091237650 = iter 44 117821138849 := by
  decide +kernel
/-- Cell 14 at j = 1387: u = 11427 + 1387*32768 = 45460643, B = 26185330450, arrivals 163/160. -/
theorem cell14_arrivals :
    iter 163 26185330450 = 1 ∧ iter 160 235667974049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26185330450 ↔ P 235667974049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 26185330450 ≠ iter k 235667974049 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1387: u = 27811 + 1387*131072 = 181824675, B = 104731012882, arrivals 181/208. -/
theorem cell16_arrivals :
    iter 181 104731012882 = 1 ∧ iter 208 942579115937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104731012882 ↔ P 942579115937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 104731012882 ≠ iter k 942579115937 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1387: u = 224419 + 1387*262144 = 363818147, B = 209559252754, arrivals 182/182. -/
theorem cell17_arrivals :
    iter 182 209559252754 = 1 ∧ iter 182 1886033274785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209559252754 ↔ P 1886033274785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 113, value 3521. -/
theorem cell17_meet : iter 113 209559252754 = iter 113 1886033274785 := by
  decide +kernel
/-- Cell 18 at j = 1387: u = 93347 + 1387*524288 = 727280803, B = 418913742610, arrivals 164/164. -/
theorem cell18_arrivals :
    iter 164 418913742610 = 1 ∧ iter 164 3770223683489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418913742610 ↔ P 3770223683489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 83, value 19505. -/
theorem cell18_meet : iter 83 418913742610 = iter 83 3770223683489 := by
  decide +kernel
/-- Cell 28 at j = 1387: u = 409824419 + 1387*452984832 = 628699786403, B = 362131076968210, arrivals 256/131. -/
theorem cell28_arrivals :
    iter 256 362131076968210 = 1 ∧ iter 131 3259179692713889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362131076968210 ↔ P 3259179692713889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 362131076968210 ≠ iter k 3259179692713889 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1387: [3, 4, 12, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12789010 ≠ iter k 115101089 ∧
    iter k 25576210 ≠ iter k 230185889 ∧
    iter k 6548909842 ≠ iter k 58940188577 ∧
    iter k 26185330450 ≠ iter k 235667974049 ∧
    iter k 104731012882 ≠ iter k 942579115937 ∧
    iter k 362131076968210 ≠ iter k 3259179692713889 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1387

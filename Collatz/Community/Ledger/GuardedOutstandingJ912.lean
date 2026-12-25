set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 912.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 912, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 912 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 912.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ912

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










/-- Cell 0 at j = 912: u = 0 + 912*2 = 1824, B = 1050706, arrivals 63/85. -/
theorem cell0_arrivals :
    iter 63 1050706 = 1 ∧ iter 85 9456353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1050706 ↔ P 9456353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 84, value 2. -/
theorem cell0_meet : iter 84 1050706 = iter 84 9456353 := by
  decide +kernel
/-- Cell 1 at j = 912: u = 1 + 912*4 = 3649, B = 2101906, arrivals 86/64. -/
theorem cell1_arrivals :
    iter 86 2101906 = 1 ∧ iter 64 18917153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2101906 ↔ P 18917153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 85, value 2. -/
theorem cell1_meet : iter 85 2101906 = iter 85 18917153 := by
  decide +kernel
/-- Cell 2 at j = 912: u = 7 + 912*8 = 7303, B = 4206610, arrivals 73/119. -/
theorem cell2_arrivals :
    iter 73 4206610 = 1 ∧ iter 119 37859489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4206610 ↔ P 37859489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 118, value 2. -/
theorem cell2_meet : iter 118 4206610 = iter 118 37859489 := by
  decide +kernel
/-- Cell 3 at j = 912: u = 11 + 912*16 = 14603, B = 8411410, arrivals 150/88. -/
theorem cell3_arrivals :
    iter 150 8411410 = 1 ∧ iter 88 75702689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8411410 ↔ P 75702689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 149, value 2. -/
theorem cell3_meet : iter 149 8411410 = iter 149 75702689 := by
  decide +kernel
/-- Cell 4 at j = 912: u = 19 + 912*32 = 29203, B = 16821010, arrivals 89/89. -/
theorem cell4_arrivals :
    iter 89 16821010 = 1 ∧ iter 89 151389089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16821010 ↔ P 151389089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 31, value 112394. -/
theorem cell4_meet : iter 31 16821010 = iter 31 151389089 := by
  decide +kernel
/-- Cell 5 at j = 912: u = 3 + 912*64 = 58371, B = 33621778, arrivals 68/198. -/
theorem cell5_arrivals :
    iter 68 33621778 = 1 ∧ iter 198 302596001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33621778 ↔ P 302596001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 197, value 2. -/
theorem cell5_meet : iter 197 33621778 = iter 197 302596001 := by
  decide +kernel
/-- Cell 6 at j = 912: u = 99 + 912*128 = 116835, B = 67297042, arrivals 107/191. -/
theorem cell6_arrivals :
    iter 107 67297042 = 1 ∧ iter 191 605673377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67297042 ↔ P 605673377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 190, value 2. -/
theorem cell6_meet : iter 190 67297042 = iter 190 605673377 := by
  decide +kernel
/-- Cell 7 at j = 912: u = 35 + 912*256 = 233507, B = 134500114, arrivals 154/154. -/
theorem cell7_arrivals :
    iter 154 134500114 = 1 ∧ iter 154 1210501025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134500114 ↔ P 1210501025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 13465199. -/
theorem cell7_meet : iter 16 134500114 = iter 16 1210501025 := by
  decide +kernel
/-- Cell 8 at j = 912: u = 419 + 912*512 = 467363, B = 269201170, arrivals 163/163. -/
theorem cell8_arrivals :
    iter 163 269201170 = 1 ∧ iter 163 2422810529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269201170 ↔ P 2422810529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 20212886. -/
theorem cell8_meet : iter 18 269201170 = iter 18 2422810529 := by
  decide +kernel
/-- Cell 9 at j = 912: u = 675 + 912*1024 = 934563, B = 538308370, arrivals 267/110. -/
theorem cell9_arrivals :
    iter 267 538308370 = 1 ∧ iter 110 4844775329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538308370 ↔ P 4844775329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 538308370 ≠ iter k 4844775329 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 912: u = 163 + 912*2048 = 1867939, B = 1075932946, arrivals 73/203. -/
theorem cell10_arrivals :
    iter 73 1075932946 = 1 ∧ iter 203 9683396513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1075932946 ↔ P 9683396513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 202, value 2. -/
theorem cell10_meet : iter 202 1075932946 = iter 202 9683396513 := by
  decide +kernel
/-- Cell 11 at j = 912: u = 1187 + 912*4096 = 3736739, B = 2152361746, arrivals 96/180. -/
theorem cell11_arrivals :
    iter 96 2152361746 = 1 ∧ iter 180 19371255713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2152361746 ↔ P 19371255713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 179, value 2. -/
theorem cell11_meet : iter 179 2152361746 = iter 179 19371255713 := by
  decide +kernel
/-- Cell 12 at j = 912: u = 7331 + 912*8192 = 7478435, B = 4307578642, arrivals 159/181. -/
theorem cell12_arrivals :
    iter 159 4307578642 = 1 ∧ iter 181 38768207777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4307578642 ↔ P 38768207777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 180, value 2. -/
theorem cell12_meet : iter 180 4307578642 = iter 180 38768207777 := by
  decide +kernel
/-- Cell 13 at j = 912: u = 3235 + 912*16384 = 14945443, B = 8608575250, arrivals 122/252. -/
theorem cell13_arrivals :
    iter 122 8608575250 = 1 ∧ iter 252 77477177249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8608575250 ↔ P 77477177249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 251, value 2. -/
theorem cell13_meet : iter 251 8608575250 = iter 251 77477177249 := by
  decide +kernel
/-- Cell 14 at j = 912: u = 11427 + 912*32768 = 29895843, B = 17220005650, arrivals 115/115. -/
theorem cell14_arrivals :
    iter 115 17220005650 = 1 ∧ iter 115 154980050849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17220005650 ↔ P 154980050849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 46, value 2559764. -/
theorem cell14_meet : iter 46 17220005650 = iter 46 154980050849 := by
  decide +kernel
/-- Cell 16 at j = 912: u = 27811 + 912*131072 = 119565475, B = 68869713682, arrivals 228/228. -/
theorem cell16_arrivals :
    iter 228 68869713682 = 1 ∧ iter 228 619827423137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68869713682 ↔ P 619827423137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 120, value 533717. -/
theorem cell16_meet : iter 120 68869713682 = iter 120 619827423137 := by
  decide +kernel
/-- Cell 17 at j = 912: u = 224419 + 912*262144 = 239299747, B = 137836654354, arrivals 164/191. -/
theorem cell17_arrivals :
    iter 164 137836654354 = 1 ∧ iter 191 1240529889185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137836654354 ↔ P 1240529889185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 137836654354 ≠ iter k 1240529889185 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 912: u = 93347 + 912*524288 = 478244003, B = 275468545810, arrivals 211/203. -/
theorem cell18_arrivals :
    iter 211 275468545810 = 1 ∧ iter 203 2479216912289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275468545810 ↔ P 2479216912289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 210, value 2. -/
theorem cell18_meet : iter 210 275468545810 = iter 210 2479216912289 := by
  decide +kernel
/-- Cell 28 at j = 912: u = 409824419 + 912*452984832 = 413531991203, B = 238194426933010, arrivals 208/208. -/
theorem cell28_arrivals :
    iter 208 238194426933010 = 1 ∧ iter 208 2143749842397089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238194426933010 ↔ P 2143749842397089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 94420626311. -/
theorem cell28_meet : iter 43 238194426933010 = iter 43 2143749842397089 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 912: [9, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 538308370 ≠ iter k 4844775329 ∧
    iter k 137836654354 ≠ iter k 1240529889185 :=
  ⟨cell9_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ912

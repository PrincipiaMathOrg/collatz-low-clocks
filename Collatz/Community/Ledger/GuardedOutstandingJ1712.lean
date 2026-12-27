set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1712.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1712, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1712 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1712.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1712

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










/-- Cell 0 at j = 1712: u = 0 + 1712*2 = 3424, B = 1972306, arrivals 97/132. -/
theorem cell0_arrivals :
    iter 97 1972306 = 1 ∧ iter 132 17750753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1972306 ↔ P 17750753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1972306 ≠ iter k 17750753 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1712: u = 1 + 1712*4 = 6849, B = 3945106, arrivals 95/122. -/
theorem cell1_arrivals :
    iter 95 3945106 = 1 ∧ iter 122 35505953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3945106 ↔ P 35505953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3945106 ≠ iter k 35505953 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1712: u = 7 + 1712*8 = 13703, B = 7893010, arrivals 58/123. -/
theorem cell2_arrivals :
    iter 58 7893010 = 1 ∧ iter 123 71037089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7893010 ↔ P 71037089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7893010 ≠ iter k 71037089 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1712: u = 11 + 1712*16 = 27403, B = 15784210, arrivals 100/116. -/
theorem cell3_arrivals :
    iter 100 15784210 = 1 ∧ iter 116 142057889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15784210 ↔ P 142057889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 115, value 2. -/
theorem cell3_meet : iter 115 15784210 = iter 115 142057889 := by
  decide +kernel
/-- Cell 4 at j = 1712: u = 19 + 1712*32 = 54803, B = 31566610, arrivals 101/101. -/
theorem cell4_arrivals :
    iter 101 31566610 = 1 ∧ iter 101 284099489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31566610 ↔ P 284099489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 56, value 30071. -/
theorem cell4_meet : iter 56 31566610 = iter 56 284099489 := by
  decide +kernel
/-- Cell 5 at j = 1712: u = 3 + 1712*64 = 109571, B = 63112978, arrivals 102/134. -/
theorem cell5_arrivals :
    iter 102 63112978 = 1 ∧ iter 134 568016801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63112978 ↔ P 568016801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 133, value 2. -/
theorem cell5_meet : iter 133 63112978 = iter 133 568016801 := by
  decide +kernel
/-- Cell 6 at j = 1712: u = 99 + 1712*128 = 219235, B = 126279442, arrivals 103/103. -/
theorem cell6_arrivals :
    iter 103 126279442 = 1 ∧ iter 103 1136514977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126279442 ↔ P 1136514977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 18000326. -/
theorem cell6_meet : iter 25 126279442 = iter 25 1136514977 := by
  decide +kernel
/-- Cell 7 at j = 1712: u = 35 + 1712*256 = 438307, B = 252464914, arrivals 104/104. -/
theorem cell7_arrivals :
    iter 104 252464914 = 1 ∧ iter 104 2272184225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252464914 ↔ P 2272184225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 25274999. -/
theorem cell7_meet : iter 16 252464914 = iter 16 2272184225 := by
  decide +kernel
/-- Cell 8 at j = 1712: u = 419 + 1712*512 = 876963, B = 505130770, arrivals 194/194. -/
theorem cell8_arrivals :
    iter 194 505130770 = 1 ∧ iter 194 4546176929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505130770 ↔ P 4546176929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 37927586. -/
theorem cell8_meet : iter 18 505130770 = iter 18 4546176929 := by
  decide +kernel
/-- Cell 9 at j = 1712: u = 675 + 1712*1024 = 1753763, B = 1010167570, arrivals 122/122. -/
theorem cell9_arrivals :
    iter 122 1010167570 = 1 ∧ iter 122 9091508129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1010167570 ↔ P 9091508129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 6749669. -/
theorem cell9_meet : iter 31 1010167570 = iter 31 9091508129 := by
  decide +kernel
/-- Cell 10 at j = 1712: u = 163 + 1712*2048 = 3506339, B = 2019651346, arrivals 150/215. -/
theorem cell10_arrivals :
    iter 150 2019651346 = 1 ∧ iter 215 18176862113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2019651346 ↔ P 18176862113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2019651346 ≠ iter k 18176862113 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1712: u = 1187 + 1712*4096 = 7013539, B = 4039798546, arrivals 124/178. -/
theorem cell11_arrivals :
    iter 124 4039798546 = 1 ∧ iter 178 36358186913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4039798546 ↔ P 36358186913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 177, value 2. -/
theorem cell11_meet : iter 177 4039798546 = iter 177 36358186913 := by
  decide +kernel
/-- Cell 12 at j = 1712: u = 7331 + 1712*8192 = 14032035, B = 8082452242, arrivals 144/109. -/
theorem cell12_arrivals :
    iter 144 8082452242 = 1 ∧ iter 109 72742070177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8082452242 ↔ P 72742070177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8082452242 ≠ iter k 72742070177 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1712: u = 3235 + 1712*16384 = 28052643, B = 16158322450, arrivals 180/210. -/
theorem cell13_arrivals :
    iter 180 16158322450 = 1 ∧ iter 210 145424902049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16158322450 ↔ P 145424902049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 209, value 2. -/
theorem cell13_meet : iter 209 16158322450 = iter 209 145424902049 := by
  decide +kernel
/-- Cell 14 at j = 1712: u = 11427 + 1712*32768 = 56110243, B = 32319500050, arrivals 143/143. -/
theorem cell14_arrivals :
    iter 143 32319500050 = 1 ∧ iter 143 290875500449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32319500050 ↔ P 290875500449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 31, value 71983397. -/
theorem cell14_meet : iter 31 32319500050 = iter 31 290875500449 := by
  decide +kernel
/-- Cell 16 at j = 1712: u = 27811 + 1712*131072 = 224423075, B = 129267691282, arrivals 202/164. -/
theorem cell16_arrivals :
    iter 202 129267691282 = 1 ∧ iter 164 1163409221537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129267691282 ↔ P 1163409221537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 201, value 2. -/
theorem cell16_meet : iter 201 129267691282 = iter 201 1163409221537 := by
  decide +kernel
/-- Cell 17 at j = 1712: u = 224419 + 1712*262144 = 449014947, B = 258632609554, arrivals 203/203. -/
theorem cell17_arrivals :
    iter 203 258632609554 = 1 ∧ iter 203 2327693485985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258632609554 ↔ P 2327693485985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 137, value 47. -/
theorem cell17_meet : iter 137 258632609554 = iter 137 2327693485985 := by
  decide +kernel
/-- Cell 18 at j = 1712: u = 93347 + 1712*524288 = 897674403, B = 517060456210, arrivals 115/115. -/
theorem cell18_arrivals :
    iter 115 517060456210 = 1 ∧ iter 115 4653544105889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517060456210 ↔ P 4653544105889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 50, value 43234499. -/
theorem cell18_meet : iter 50 517060456210 = iter 50 4653544105889 := by
  decide +kernel
/-- Cell 28 at j = 1712: u = 409824419 + 1712*452984832 = 775919856803, B = 446929837518610, arrivals 293/209. -/
theorem cell28_arrivals :
    iter 293 446929837518610 = 1 ∧ iter 209 4022368537667489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446929837518610 ↔ P 4022368537667489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 292, value 2. -/
theorem cell28_meet : iter 292 446929837518610 = iter 292 4022368537667489 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1712: [0, 1, 2, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1972306 ≠ iter k 17750753 ∧
    iter k 3945106 ≠ iter k 35505953 ∧
    iter k 7893010 ≠ iter k 71037089 ∧
    iter k 2019651346 ≠ iter k 18176862113 ∧
    iter k 8082452242 ≠ iter k 72742070177 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1712

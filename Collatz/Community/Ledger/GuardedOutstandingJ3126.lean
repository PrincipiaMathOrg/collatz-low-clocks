set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3126.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3126, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3126 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3126.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3126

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










/-- Cell 0 at j = 3126: u = 0 + 3126*2 = 6252, B = 3601234, arrivals 79/106. -/
theorem cell0_arrivals :
    iter 79 3601234 = 1 ∧ iter 106 32411105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3601234 ↔ P 32411105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3601234 ≠ iter k 32411105 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3126: u = 1 + 3126*4 = 12505, B = 7202962, arrivals 126/126. -/
theorem cell1_arrivals :
    iter 126 7202962 = 1 ∧ iter 126 64826657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7202962 ↔ P 64826657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 40, value 68528. -/
theorem cell1_meet : iter 40 7202962 = iter 40 64826657 := by
  decide +kernel
/-- Cell 2 at j = 3126: u = 7 + 3126*8 = 25015, B = 14408722, arrivals 154/135. -/
theorem cell2_arrivals :
    iter 154 14408722 = 1 ∧ iter 135 129678497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14408722 ↔ P 129678497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14408722 ≠ iter k 129678497 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3126: u = 11 + 3126*16 = 50027, B = 28815634, arrivals 71/82. -/
theorem cell3_arrivals :
    iter 71 28815634 = 1 ∧ iter 82 259340705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28815634 ↔ P 259340705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28815634 ≠ iter k 259340705 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3126: u = 19 + 3126*32 = 100051, B = 57629458, arrivals 72/175. -/
theorem cell4_arrivals :
    iter 72 57629458 = 1 ∧ iter 175 518665121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57629458 ↔ P 518665121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57629458 ≠ iter k 518665121 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3126: u = 3 + 3126*64 = 200067, B = 115238674, arrivals 100/119. -/
theorem cell5_arrivals :
    iter 100 115238674 = 1 ∧ iter 119 1037148065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115238674 ↔ P 1037148065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 115238674 ≠ iter k 1037148065 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3126: u = 99 + 3126*128 = 400227, B = 230530834, arrivals 185/101. -/
theorem cell6_arrivals :
    iter 185 230530834 = 1 ∧ iter 101 2074777505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230530834 ↔ P 2074777505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 184, value 2. -/
theorem cell6_meet : iter 184 230530834 = iter 184 2074777505 := by
  decide +kernel
/-- Cell 7 at j = 3126: u = 35 + 3126*256 = 800291, B = 460967698, arrivals 186/102. -/
theorem cell7_arrivals :
    iter 186 460967698 = 1 ∧ iter 102 4148709281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460967698 ↔ P 4148709281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 185, value 2. -/
theorem cell7_meet : iter 185 460967698 = iter 185 4148709281 := by
  decide +kernel
/-- Cell 8 at j = 3126: u = 419 + 3126*512 = 1600931, B = 922136338, arrivals 103/103. -/
theorem cell8_arrivals :
    iter 103 922136338 = 1 ∧ iter 103 8299227041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 922136338 ↔ P 8299227041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 71, value 19541. -/
theorem cell8_meet : iter 71 922136338 = iter 71 8299227041 := by
  decide +kernel
/-- Cell 9 at j = 3126: u = 675 + 3126*1024 = 3201699, B = 1844178706, arrivals 142/142. -/
theorem cell9_arrivals :
    iter 142 1844178706 = 1 ∧ iter 142 16597608353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1844178706 ↔ P 16597608353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 57, value 292745. -/
theorem cell9_meet : iter 57 1844178706 = iter 57 16597608353 := by
  decide +kernel
/-- Cell 10 at j = 3126: u = 163 + 3126*2048 = 6402211, B = 3687673618, arrivals 73/105. -/
theorem cell10_arrivals :
    iter 73 3687673618 = 1 ∧ iter 105 33189062561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3687673618 ↔ P 33189062561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 104, value 2. -/
theorem cell10_meet : iter 104 3687673618 = iter 104 33189062561 := by
  decide +kernel
/-- Cell 11 at j = 3126: u = 1187 + 3126*4096 = 12805283, B = 7375843090, arrivals 125/125. -/
theorem cell11_arrivals :
    iter 125 7375843090 = 1 ∧ iter 125 66382587809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7375843090 ↔ P 66382587809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 110887643. -/
theorem cell11_meet : iter 33 7375843090 = iter 33 66382587809 := by
  decide +kernel
/-- Cell 12 at j = 3126: u = 7331 + 3126*8192 = 25615523, B = 14754541330, arrivals 164/145. -/
theorem cell12_arrivals :
    iter 164 14754541330 = 1 ∧ iter 145 132790871969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14754541330 ↔ P 132790871969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14754541330 ≠ iter k 132790871969 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3126: u = 3235 + 3126*16384 = 51219619, B = 29502500626, arrivals 146/192. -/
theorem cell13_arrivals :
    iter 146 29502500626 = 1 ∧ iter 192 265522505633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29502500626 ↔ P 265522505633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 191, value 2. -/
theorem cell13_meet : iter 191 29502500626 = iter 191 265522505633 := by
  decide +kernel
/-- Cell 14 at j = 3126: u = 11427 + 3126*32768 = 102444195, B = 59007856402, arrivals 128/277. -/
theorem cell14_arrivals :
    iter 128 59007856402 = 1 ∧ iter 277 531070707617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59007856402 ↔ P 531070707617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 59007856402 ≠ iter k 531070707617 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3126: u = 27811 + 3126*131072 = 409758883, B = 236021116690, arrivals 195/195. -/
theorem cell16_arrivals :
    iter 195 236021116690 = 1 ∧ iter 195 2124190050209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236021116690 ↔ P 2124190050209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 115, value 6503402. -/
theorem cell16_meet : iter 115 236021116690 = iter 115 2124190050209 := by
  decide +kernel
/-- Cell 17 at j = 3126: u = 224419 + 3126*262144 = 819686563, B = 472139460370, arrivals 150/180. -/
theorem cell17_arrivals :
    iter 150 472139460370 = 1 ∧ iter 180 4249255143329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472139460370 ↔ P 4249255143329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 179, value 2. -/
theorem cell17_meet : iter 179 472139460370 = iter 179 4249255143329 := by
  decide +kernel
/-- Cell 18 at j = 3126: u = 93347 + 3126*524288 = 1639017635, B = 944074157842, arrivals 151/113. -/
theorem cell18_arrivals :
    iter 151 944074157842 = 1 ∧ iter 113 8496667420577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 944074157842 ↔ P 8496667420577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 150, value 2. -/
theorem cell18_meet : iter 150 944074157842 = iter 150 8496667420577 := by
  decide +kernel
/-- Cell 28 at j = 3126: u = 409824419 + 3126*452984832 = 1416440409251, B = 815869675728658, arrivals 194/156. -/
theorem cell28_arrivals :
    iter 194 815869675728658 = 1 ∧ iter 156 7342827081557921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 815869675728658 ↔ P 7342827081557921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 193, value 2. -/
theorem cell28_meet : iter 193 815869675728658 = iter 193 7342827081557921 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3126: [0, 2, 3, 4, 5, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3601234 ≠ iter k 32411105 ∧
    iter k 14408722 ≠ iter k 129678497 ∧
    iter k 28815634 ≠ iter k 259340705 ∧
    iter k 57629458 ≠ iter k 518665121 ∧
    iter k 115238674 ≠ iter k 1037148065 ∧
    iter k 14754541330 ≠ iter k 132790871969 ∧
    iter k 59007856402 ≠ iter k 531070707617 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3126

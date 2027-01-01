set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3902.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3902, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3902 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3902.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3902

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










/-- Cell 0 at j = 3902: u = 0 + 3902*2 = 7804, B = 4495186, arrivals 54/138. -/
theorem cell0_arrivals :
    iter 54 4495186 = 1 ∧ iter 138 40456673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4495186 ↔ P 40456673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 4495186 = iter 137 40456673 := by
  decide +kernel
/-- Cell 1 at j = 3902: u = 1 + 3902*4 = 15609, B = 8990866, arrivals 77/120. -/
theorem cell1_arrivals :
    iter 77 8990866 = 1 ∧ iter 120 80917793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8990866 ↔ P 80917793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8990866 ≠ iter k 80917793 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3902: u = 7 + 3902*8 = 31223, B = 17984530, arrivals 121/162. -/
theorem cell2_arrivals :
    iter 121 17984530 = 1 ∧ iter 162 161860769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17984530 ↔ P 161860769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17984530 ≠ iter k 161860769 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3902: u = 11 + 3902*16 = 62443, B = 35967250, arrivals 79/179. -/
theorem cell3_arrivals :
    iter 79 35967250 = 1 ∧ iter 179 323705249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35967250 ↔ P 323705249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 178, value 2. -/
theorem cell3_meet : iter 178 35967250 = iter 178 323705249 := by
  decide +kernel
/-- Cell 4 at j = 3902: u = 19 + 3902*32 = 124883, B = 71932690, arrivals 66/115. -/
theorem cell4_arrivals :
    iter 66 71932690 = 1 ∧ iter 115 647394209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71932690 ↔ P 647394209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71932690 ≠ iter k 647394209 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3902: u = 3 + 3902*64 = 249731, B = 143845138, arrivals 97/170. -/
theorem cell5_arrivals :
    iter 97 143845138 = 1 ∧ iter 170 1294606241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143845138 ↔ P 1294606241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 143845138 ≠ iter k 1294606241 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3902: u = 99 + 3902*128 = 499555, B = 287743762, arrivals 152/152. -/
theorem cell6_arrivals :
    iter 152 287743762 = 1 ∧ iter 152 2589693857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287743762 ↔ P 2589693857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 13672010. -/
theorem cell6_meet : iter 25 287743762 = iter 25 2589693857 := by
  decide +kernel
/-- Cell 7 at j = 3902: u = 35 + 3902*256 = 998947, B = 575393554, arrivals 172/99. -/
theorem cell7_arrivals :
    iter 172 575393554 = 1 ∧ iter 99 5178541985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575393554 ↔ P 5178541985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 575393554 ≠ iter k 5178541985 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3902: u = 419 + 3902*512 = 1998243, B = 1150988050, arrivals 257/257. -/
theorem cell8_arrivals :
    iter 257 1150988050 = 1 ∧ iter 257 10358892449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1150988050 ↔ P 10358892449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 129632366. -/
theorem cell8_meet : iter 19 1150988050 = iter 19 10358892449 := by
  decide +kernel
/-- Cell 9 at j = 3902: u = 675 + 3902*1024 = 3996323, B = 2301882130, arrivals 147/136. -/
theorem cell9_arrivals :
    iter 147 2301882130 = 1 ∧ iter 136 20716939169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2301882130 ↔ P 20716939169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2301882130 ≠ iter k 20716939169 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3902: u = 163 + 3902*2048 = 7991459, B = 4603080466, arrivals 259/102. -/
theorem cell10_arrivals :
    iter 259 4603080466 = 1 ∧ iter 102 41427724193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4603080466 ↔ P 41427724193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4603080466 ≠ iter k 41427724193 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3902: u = 1187 + 3902*4096 = 15983779, B = 9206656786, arrivals 187/103. -/
theorem cell11_arrivals :
    iter 187 9206656786 = 1 ∧ iter 103 82859911073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9206656786 ↔ P 82859911073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 186, value 2. -/
theorem cell11_meet : iter 186 9206656786 = iter 186 82859911073 := by
  decide +kernel
/-- Cell 12 at j = 3902: u = 7331 + 3902*8192 = 31972515, B = 18416168722, arrivals 169/261. -/
theorem cell12_arrivals :
    iter 169 18416168722 = 1 ∧ iter 261 165745518497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18416168722 ↔ P 165745518497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 260, value 2. -/
theorem cell12_meet : iter 260 18416168722 = iter 260 165745518497 := by
  decide +kernel
/-- Cell 13 at j = 3902: u = 3235 + 3902*16384 = 63933603, B = 36825755410, arrivals 262/262. -/
theorem cell13_arrivals :
    iter 262 36825755410 = 1 ∧ iter 262 331431798689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36825755410 ↔ P 331431798689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 127, value 60203. -/
theorem cell13_meet : iter 127 36825755410 = iter 127 331431798689 := by
  decide +kernel
/-- Cell 14 at j = 3902: u = 11427 + 3902*32768 = 127872163, B = 73654365970, arrivals 125/122. -/
theorem cell14_arrivals :
    iter 125 73654365970 = 1 ∧ iter 122 662889293729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73654365970 ↔ P 662889293729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 73654365970 ≠ iter k 662889293729 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3902: u = 27811 + 3902*131072 = 511470755, B = 294607154962, arrivals 181/181. -/
theorem cell16_arrivals :
    iter 181 294607154962 = 1 ∧ iter 181 2651464394657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294607154962 ↔ P 2651464394657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 91, value 39062. -/
theorem cell16_meet : iter 91 294607154962 = iter 91 2651464394657 := by
  decide +kernel
/-- Cell 17 at j = 3902: u = 224419 + 3902*262144 = 1023110307, B = 589311536914, arrivals 163/177. -/
theorem cell17_arrivals :
    iter 163 589311536914 = 1 ∧ iter 177 5303803832225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589311536914 ↔ P 5303803832225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 176, value 2. -/
theorem cell17_meet : iter 176 589311536914 = iter 176 5303803832225 := by
  decide +kernel
/-- Cell 18 at j = 3902: u = 93347 + 3902*524288 = 2045865123, B = 1178418310930, arrivals 167/164. -/
theorem cell18_arrivals :
    iter 167 1178418310930 = 1 ∧ iter 164 10605764798369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1178418310930 ↔ P 10605764798369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1178418310930 ≠ iter k 10605764798369 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3902: u = 409824419 + 3902*452984832 = 1767956638883, B = 1018343023996690, arrivals 234/234. -/
theorem cell28_arrivals :
    iter 234 1018343023996690 = 1 ∧ iter 234 9165087215970209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1018343023996690 ↔ P 9165087215970209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 157, value 91550. -/
theorem cell28_meet : iter 157 1018343023996690 = iter 157 9165087215970209 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3902: [1, 2, 4, 5, 7, 9, 10, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8990866 ≠ iter k 80917793 ∧
    iter k 17984530 ≠ iter k 161860769 ∧
    iter k 71932690 ≠ iter k 647394209 ∧
    iter k 143845138 ≠ iter k 1294606241 ∧
    iter k 575393554 ≠ iter k 5178541985 ∧
    iter k 2301882130 ≠ iter k 20716939169 ∧
    iter k 4603080466 ≠ iter k 41427724193 ∧
    iter k 73654365970 ≠ iter k 662889293729 ∧
    iter k 1178418310930 ≠ iter k 10605764798369 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3902

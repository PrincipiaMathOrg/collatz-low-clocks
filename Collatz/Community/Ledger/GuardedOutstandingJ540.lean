set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 540.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 540, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 540 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 540.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ540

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










/-- Cell 0 at j = 540: u = 0 + 540*2 = 1080, B = 622162, arrivals 86/151. -/
theorem cell0_arrivals :
    iter 86 622162 = 1 ∧ iter 151 5599457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 622162 ↔ P 5599457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 622162 ≠ iter k 5599457 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 540: u = 1 + 540*4 = 2161, B = 1244818, arrivals 76/76. -/
theorem cell1_arrivals :
    iter 76 1244818 = 1 ∧ iter 76 11203361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1244818 ↔ P 11203361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 45, value 371. -/
theorem cell1_meet : iter 45 1244818 = iter 45 11203361 := by
  decide +kernel
/-- Cell 2 at j = 540: u = 7 + 540*8 = 4327, B = 2492434, arrivals 107/69. -/
theorem cell2_arrivals :
    iter 107 2492434 = 1 ∧ iter 69 22431905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2492434 ↔ P 22431905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 106, value 2. -/
theorem cell2_meet : iter 106 2492434 = iter 106 22431905 := by
  decide +kernel
/-- Cell 3 at j = 540: u = 11 + 540*16 = 8651, B = 4983058, arrivals 92/92. -/
theorem cell3_arrivals :
    iter 92 4983058 = 1 ∧ iter 92 44847521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4983058 ↔ P 44847521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 1598183. -/
theorem cell3_meet : iter 27 4983058 = iter 27 44847521 := by
  decide +kernel
/-- Cell 4 at j = 540: u = 19 + 540*32 = 17299, B = 9964306, arrivals 79/71. -/
theorem cell4_arrivals :
    iter 79 9964306 = 1 ∧ iter 71 89678753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9964306 ↔ P 89678753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 78, value 2. -/
theorem cell4_meet : iter 78 9964306 = iter 78 89678753 := by
  decide +kernel
/-- Cell 5 at j = 540: u = 3 + 540*64 = 34563, B = 19908370, arrivals 110/156. -/
theorem cell5_arrivals :
    iter 110 19908370 = 1 ∧ iter 156 179175329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19908370 ↔ P 179175329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 155, value 2. -/
theorem cell5_meet : iter 155 19908370 = iter 155 179175329 := by
  decide +kernel
/-- Cell 6 at j = 540: u = 99 + 540*128 = 69219, B = 39870226, arrivals 165/138. -/
theorem cell6_arrivals :
    iter 165 39870226 = 1 ∧ iter 138 358832033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39870226 ↔ P 358832033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 39870226 ≠ iter k 358832033 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 540: u = 35 + 540*256 = 138275, B = 79646482, arrivals 158/158. -/
theorem cell7_arrivals :
    iter 158 79646482 = 1 ∧ iter 158 716818337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79646482 ↔ P 716818337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 7973642. -/
theorem cell7_meet : iter 16 79646482 = iter 16 716818337 := by
  decide +kernel
/-- Cell 8 at j = 540: u = 419 + 540*512 = 276899, B = 159493906, arrivals 205/83. -/
theorem cell8_arrivals :
    iter 205 159493906 = 1 ∧ iter 83 1435445153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159493906 ↔ P 1435445153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 204, value 2. -/
theorem cell8_meet : iter 204 159493906 = iter 204 1435445153 := by
  decide +kernel
/-- Cell 9 at j = 540: u = 675 + 540*1024 = 553635, B = 318893842, arrivals 76/76. -/
theorem cell9_arrivals :
    iter 76 318893842 = 1 ∧ iter 76 2870044577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318893842 ↔ P 2870044577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 5682035. -/
theorem cell9_meet : iter 28 318893842 = iter 28 2870044577 := by
  decide +kernel
/-- Cell 10 at j = 540: u = 163 + 540*2048 = 1106083, B = 637103890, arrivals 161/183. -/
theorem cell10_arrivals :
    iter 161 637103890 = 1 ∧ iter 183 5733935009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 637103890 ↔ P 5733935009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 182, value 2. -/
theorem cell10_meet : iter 182 637103890 = iter 182 5733935009 := by
  decide +kernel
/-- Cell 11 at j = 540: u = 1187 + 540*4096 = 2213027, B = 1274703634, arrivals 189/181. -/
theorem cell11_arrivals :
    iter 189 1274703634 = 1 ∧ iter 181 11472332705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1274703634 ↔ P 11472332705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 188, value 2. -/
theorem cell11_meet : iter 188 1274703634 = iter 188 11472332705 := by
  decide +kernel
/-- Cell 12 at j = 540: u = 7331 + 540*8192 = 4431011, B = 2552262418, arrivals 117/144. -/
theorem cell12_arrivals :
    iter 117 2552262418 = 1 ∧ iter 144 22970361761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2552262418 ↔ P 22970361761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2552262418 ≠ iter k 22970361761 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 540: u = 3235 + 540*16384 = 8850595, B = 5097942802, arrivals 229/134. -/
theorem cell13_arrivals :
    iter 229 5097942802 = 1 ∧ iter 134 45881485217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5097942802 ↔ P 45881485217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5097942802 ≠ iter k 45881485217 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 540: u = 11427 + 540*32768 = 17706147, B = 10198740754, arrivals 192/192. -/
theorem cell14_arrivals :
    iter 192 10198740754 = 1 ∧ iter 192 91788666785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10198740754 ↔ P 91788666785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 85, value 28847. -/
theorem cell14_meet : iter 85 10198740754 = iter 85 91788666785 := by
  decide +kernel
/-- Cell 16 at j = 540: u = 27811 + 540*131072 = 70806691, B = 40784654098, arrivals 189/140. -/
theorem cell16_arrivals :
    iter 189 40784654098 = 1 ∧ iter 140 367061886881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40784654098 ↔ P 367061886881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 40784654098 ≠ iter k 367061886881 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 540: u = 224419 + 540*262144 = 141782179, B = 81666535186, arrivals 176/122. -/
theorem cell17_arrivals :
    iter 176 81666535186 = 1 ∧ iter 122 734998816673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81666535186 ↔ P 734998816673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 175, value 2. -/
theorem cell17_meet : iter 175 81666535186 = iter 175 734998816673 := by
  decide +kernel
/-- Cell 18 at j = 540: u = 93347 + 540*524288 = 283208867, B = 163128307474, arrivals 215/253. -/
theorem cell18_arrivals :
    iter 215 163128307474 = 1 ∧ iter 253 1468154767265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163128307474 ↔ P 1468154767265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 252, value 2. -/
theorem cell18_meet : iter 252 163128307474 = iter 252 1468154767265 := by
  decide +kernel
/-- Cell 28 at j = 540: u = 409824419 + 540*452984832 = 245021633699, B = 141132461010706, arrivals 182/193. -/
theorem cell28_arrivals :
    iter 182 141132461010706 = 1 ∧ iter 193 1270192149096353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141132461010706 ↔ P 1270192149096353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 141132461010706 ≠ iter k 1270192149096353 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 540: [0, 6, 12, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 622162 ≠ iter k 5599457 ∧
    iter k 39870226 ≠ iter k 358832033 ∧
    iter k 2552262418 ≠ iter k 22970361761 ∧
    iter k 5097942802 ≠ iter k 45881485217 ∧
    iter k 40784654098 ≠ iter k 367061886881 ∧
    iter k 141132461010706 ≠ iter k 1270192149096353 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ540

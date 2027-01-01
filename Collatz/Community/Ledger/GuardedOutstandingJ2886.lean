set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2886.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2886, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2886 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2886.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2886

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










/-- Cell 0 at j = 2886: u = 0 + 2886*2 = 5772, B = 3324754, arrivals 117/79. -/
theorem cell0_arrivals :
    iter 117 3324754 = 1 ∧ iter 79 29922785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3324754 ↔ P 29922785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 116, value 2. -/
theorem cell0_meet : iter 116 3324754 = iter 116 29922785 := by
  decide +kernel
/-- Cell 1 at j = 2886: u = 1 + 2886*4 = 11545, B = 6650002, arrivals 72/118. -/
theorem cell1_arrivals :
    iter 72 6650002 = 1 ∧ iter 118 59850017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6650002 ↔ P 59850017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 117, value 2. -/
theorem cell1_meet : iter 117 6650002 = iter 117 59850017 := by
  decide +kernel
/-- Cell 2 at j = 2886: u = 7 + 2886*8 = 23095, B = 13302802, arrivals 95/195. -/
theorem cell2_arrivals :
    iter 95 13302802 = 1 ∧ iter 195 119725217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13302802 ↔ P 119725217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 194, value 2. -/
theorem cell2_meet : iter 194 13302802 = iter 194 119725217 := by
  decide +kernel
/-- Cell 3 at j = 2886: u = 11 + 2886*16 = 46187, B = 26603794, arrivals 120/166. -/
theorem cell3_arrivals :
    iter 120 26603794 = 1 ∧ iter 166 239434145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26603794 ↔ P 239434145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 165, value 2. -/
theorem cell3_meet : iter 165 26603794 = iter 165 239434145 := by
  decide +kernel
/-- Cell 4 at j = 2886: u = 19 + 2886*32 = 92371, B = 53205778, arrivals 140/140. -/
theorem cell4_arrivals :
    iter 140 53205778 = 1 ∧ iter 140 478852001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53205778 ↔ P 478852001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 51, value 2225. -/
theorem cell4_meet : iter 51 53205778 = iter 51 478852001 := by
  decide +kernel
/-- Cell 5 at j = 2886: u = 3 + 2886*64 = 184707, B = 106391314, arrivals 98/122. -/
theorem cell5_arrivals :
    iter 98 106391314 = 1 ∧ iter 122 957521825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106391314 ↔ P 957521825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 121, value 2. -/
theorem cell5_meet : iter 121 106391314 = iter 121 957521825 := by
  decide +kernel
/-- Cell 6 at j = 2886: u = 99 + 2886*128 = 369507, B = 212836114, arrivals 131/131. -/
theorem cell6_arrivals :
    iter 131 212836114 = 1 ∧ iter 131 1915525025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212836114 ↔ P 1915525025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 42, value 1518635. -/
theorem cell6_meet : iter 42 212836114 = iter 42 1915525025 := by
  decide +kernel
/-- Cell 7 at j = 2886: u = 35 + 2886*256 = 738851, B = 425578258, arrivals 181/124. -/
theorem cell7_arrivals :
    iter 181 425578258 = 1 ∧ iter 124 3830204321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425578258 ↔ P 3830204321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 425578258 ≠ iter k 3830204321 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2886: u = 419 + 2886*512 = 1478051, B = 851357458, arrivals 133/163. -/
theorem cell8_arrivals :
    iter 133 851357458 = 1 ∧ iter 163 7662217121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 851357458 ↔ P 7662217121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 162, value 2. -/
theorem cell8_meet : iter 162 851357458 = iter 162 7662217121 := by
  decide +kernel
/-- Cell 9 at j = 2886: u = 675 + 2886*1024 = 2955939, B = 1702620946, arrivals 164/172. -/
theorem cell9_arrivals :
    iter 164 1702620946 = 1 ∧ iter 172 15323588513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1702620946 ↔ P 15323588513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 171, value 2. -/
theorem cell9_meet : iter 171 1702620946 = iter 171 15323588513 := by
  decide +kernel
/-- Cell 10 at j = 2886: u = 163 + 2886*2048 = 5910691, B = 3404558098, arrivals 103/138. -/
theorem cell10_arrivals :
    iter 103 3404558098 = 1 ∧ iter 138 30641022881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3404558098 ↔ P 30641022881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3404558098 ≠ iter k 30641022881 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2886: u = 1187 + 2886*4096 = 11822243, B = 6809612050, arrivals 136/136. -/
theorem cell11_arrivals :
    iter 136 6809612050 = 1 ∧ iter 136 61286508449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6809612050 ↔ P 61286508449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 79, value 136964. -/
theorem cell11_meet : iter 79 6809612050 = iter 79 61286508449 := by
  decide +kernel
/-- Cell 12 at j = 2886: u = 7331 + 2886*8192 = 23649443, B = 13622079250, arrivals 129/167. -/
theorem cell12_arrivals :
    iter 129 13622079250 = 1 ∧ iter 167 122598713249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13622079250 ↔ P 122598713249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 166, value 2. -/
theorem cell12_meet : iter 166 13622079250 = iter 166 122598713249 := by
  decide +kernel
/-- Cell 13 at j = 2886: u = 3235 + 2886*16384 = 47287459, B = 27237576466, arrivals 157/222. -/
theorem cell13_arrivals :
    iter 157 27237576466 = 1 ∧ iter 222 245138188193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27237576466 ↔ P 245138188193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27237576466 ≠ iter k 245138188193 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2886: u = 11427 + 2886*32768 = 94579875, B = 54478008082, arrivals 177/158. -/
theorem cell14_arrivals :
    iter 177 54478008082 = 1 ∧ iter 158 490302072737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54478008082 ↔ P 490302072737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 54478008082 ≠ iter k 490302072737 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2886: u = 27811 + 2886*131072 = 378301603, B = 217901723410, arrivals 125/190. -/
theorem cell16_arrivals :
    iter 125 217901723410 = 1 ∧ iter 190 1961115510689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217901723410 ↔ P 1961115510689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 217901723410 ≠ iter k 1961115510689 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2886: u = 224419 + 2886*262144 = 756772003, B = 435900673810, arrivals 142/142. -/
theorem cell17_arrivals :
    iter 142 435900673810 = 1 ∧ iter 142 3923106064289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435900673810 ↔ P 3923106064289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 109, value 4340. -/
theorem cell17_meet : iter 109 435900673810 = iter 109 3923106064289 := by
  decide +kernel
/-- Cell 18 at j = 2886: u = 93347 + 2886*524288 = 1513188515, B = 871596584722, arrivals 211/211. -/
theorem cell18_arrivals :
    iter 211 871596584722 = 1 ∧ iter 211 7844369262497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 871596584722 ↔ P 7844369262497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 102, value 1110611. -/
theorem cell18_meet : iter 102 871596584722 = iter 102 7844369262497 := by
  decide +kernel
/-- Cell 28 at j = 2886: u = 409824419 + 2886*452984832 = 1307724049571, B = 753249052552978, arrivals 254/254. -/
theorem cell28_arrivals :
    iter 254 753249052552978 = 1 ∧ iter 254 6779241472976801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 753249052552978 ↔ P 6779241472976801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 48, value 27992723303. -/
theorem cell28_meet : iter 48 753249052552978 = iter 48 6779241472976801 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2886: [7, 10, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 425578258 ≠ iter k 3830204321 ∧
    iter k 3404558098 ≠ iter k 30641022881 ∧
    iter k 27237576466 ≠ iter k 245138188193 ∧
    iter k 54478008082 ≠ iter k 490302072737 ∧
    iter k 217901723410 ≠ iter k 1961115510689 :=
  ⟨cell7_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2886

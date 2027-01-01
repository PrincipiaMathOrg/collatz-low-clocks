set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3890.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3890, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3890 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3890.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3890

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










/-- Cell 0 at j = 3890: u = 0 + 3890*2 = 7780, B = 4481362, arrivals 165/222. -/
theorem cell0_arrivals :
    iter 165 4481362 = 1 ∧ iter 222 40332257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4481362 ↔ P 40332257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4481362 ≠ iter k 40332257 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3890: u = 1 + 3890*4 = 15561, B = 8963218, arrivals 82/82. -/
theorem cell1_arrivals :
    iter 82 8963218 = 1 ∧ iter 82 80668961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8963218 ↔ P 80668961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 21, value 757127. -/
theorem cell1_meet : iter 21 8963218 = iter 21 80668961 := by
  decide +kernel
/-- Cell 2 at j = 3890: u = 7 + 3890*8 = 31127, B = 17929234, arrivals 167/102. -/
theorem cell2_arrivals :
    iter 167 17929234 = 1 ∧ iter 102 161363105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17929234 ↔ P 161363105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17929234 ≠ iter k 161363105 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3890: u = 11 + 3890*16 = 62251, B = 35856658, arrivals 114/187. -/
theorem cell3_arrivals :
    iter 114 35856658 = 1 ∧ iter 187 322709921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35856658 ↔ P 322709921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35856658 ≠ iter k 322709921 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3890: u = 19 + 3890*32 = 124499, B = 71711506, arrivals 85/169. -/
theorem cell4_arrivals :
    iter 85 71711506 = 1 ∧ iter 169 645403553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71711506 ↔ P 645403553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 71711506 = iter 168 645403553 := by
  decide +kernel
/-- Cell 5 at j = 3890: u = 3 + 3890*64 = 248963, B = 143402770, arrivals 143/105. -/
theorem cell5_arrivals :
    iter 143 143402770 = 1 ∧ iter 105 1290624929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143402770 ↔ P 1290624929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 142, value 2. -/
theorem cell5_meet : iter 142 143402770 = iter 142 1290624929 := by
  decide +kernel
/-- Cell 6 at j = 3890: u = 99 + 3890*128 = 498019, B = 286859026, arrivals 236/236. -/
theorem cell6_arrivals :
    iter 236 286859026 = 1 ∧ iter 236 2581731233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286859026 ↔ P 2581731233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 53, value 19671518. -/
theorem cell6_meet : iter 53 286859026 = iter 53 2581731233 := by
  decide +kernel
/-- Cell 7 at j = 3890: u = 35 + 3890*256 = 995875, B = 573624082, arrivals 191/172. -/
theorem cell7_arrivals :
    iter 191 573624082 = 1 ∧ iter 172 5162616737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573624082 ↔ P 5162616737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 573624082 ≠ iter k 5162616737 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3890: u = 419 + 3890*512 = 1992099, B = 1147449106, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 1147449106 = 1 ∧ iter 119 10327041953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1147449106 ↔ P 10327041953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 193850678. -/
theorem cell8_meet : iter 20 1147449106 = iter 20 10327041953 := by
  decide +kernel
/-- Cell 9 at j = 3890: u = 675 + 3890*1024 = 3984035, B = 2294804242, arrivals 90/185. -/
theorem cell9_arrivals :
    iter 90 2294804242 = 1 ∧ iter 185 20653238177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2294804242 ↔ P 20653238177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2294804242 ≠ iter k 20653238177 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3890: u = 163 + 3890*2048 = 7966883, B = 4588924690, arrivals 156/156. -/
theorem cell10_arrivals :
    iter 156 4588924690 = 1 ∧ iter 156 41300322209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4588924690 ↔ P 41300322209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 37, value 4311839. -/
theorem cell10_meet : iter 37 4588924690 = iter 37 41300322209 := by
  decide +kernel
/-- Cell 11 at j = 3890: u = 1187 + 3890*4096 = 15934627, B = 9178345234, arrivals 176/241. -/
theorem cell11_arrivals :
    iter 176 9178345234 = 1 ∧ iter 241 82605107105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9178345234 ↔ P 82605107105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9178345234 ≠ iter k 82605107105 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3890: u = 7331 + 3890*8192 = 31874211, B = 18359545618, arrivals 112/242. -/
theorem cell12_arrivals :
    iter 112 18359545618 = 1 ∧ iter 242 165235910561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18359545618 ↔ P 165235910561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 241, value 2. -/
theorem cell12_meet : iter 241 18359545618 = iter 241 165235910561 := by
  decide +kernel
/-- Cell 13 at j = 3890: u = 3235 + 3890*16384 = 63736995, B = 36712509202, arrivals 189/113. -/
theorem cell13_arrivals :
    iter 189 36712509202 = 1 ∧ iter 113 330412582817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36712509202 ↔ P 330412582817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 188, value 2. -/
theorem cell13_meet : iter 188 36712509202 = iter 188 330412582817 := by
  decide +kernel
/-- Cell 14 at j = 3890: u = 11427 + 3890*32768 = 127478947, B = 73427873554, arrivals 198/160. -/
theorem cell14_arrivals :
    iter 198 73427873554 = 1 ∧ iter 160 660850861985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73427873554 ↔ P 660850861985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 197, value 2. -/
theorem cell14_meet : iter 197 73427873554 = iter 197 660850861985 := by
  decide +kernel
/-- Cell 16 at j = 3890: u = 27811 + 3890*131072 = 509897891, B = 293701185298, arrivals 200/200. -/
theorem cell16_arrivals :
    iter 200 293701185298 = 1 ∧ iter 200 2643310667681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293701185298 ↔ P 2643310667681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 44, value 6467978. -/
theorem cell16_meet : iter 44 293701185298 = iter 44 2643310667681 := by
  decide +kernel
/-- Cell 17 at j = 3890: u = 224419 + 3890*262144 = 1019964579, B = 587499597586, arrivals 239/201. -/
theorem cell17_arrivals :
    iter 239 587499597586 = 1 ∧ iter 201 5287496378273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587499597586 ↔ P 5287496378273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 587499597586 = iter 238 5287496378273 := by
  decide +kernel
/-- Cell 18 at j = 3890: u = 93347 + 3890*524288 = 2039573667, B = 1174794432274, arrivals 202/164. -/
theorem cell18_arrivals :
    iter 202 1174794432274 = 1 ∧ iter 164 10573149890465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1174794432274 ↔ P 10573149890465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 1174794432274 = iter 201 10573149890465 := by
  decide +kernel
/-- Cell 28 at j = 3890: u = 409824419 + 3890*452984832 = 1762520820899, B = 1015211992837906, arrivals 253/169. -/
theorem cell28_arrivals :
    iter 253 1015211992837906 = 1 ∧ iter 169 9136907935541153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1015211992837906 ↔ P 9136907935541153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 252, value 2. -/
theorem cell28_meet : iter 252 1015211992837906 = iter 252 9136907935541153 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3890: [0, 2, 3, 7, 9, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4481362 ≠ iter k 40332257 ∧
    iter k 17929234 ≠ iter k 161363105 ∧
    iter k 35856658 ≠ iter k 322709921 ∧
    iter k 573624082 ≠ iter k 5162616737 ∧
    iter k 2294804242 ≠ iter k 20653238177 ∧
    iter k 9178345234 ≠ iter k 82605107105 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ3890

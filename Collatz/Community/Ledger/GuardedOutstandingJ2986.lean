set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2986.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2986, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2986 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2986.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2986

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










/-- Cell 0 at j = 2986: u = 0 + 2986*2 = 5972, B = 3439954, arrivals 87/125. -/
theorem cell0_arrivals :
    iter 87 3439954 = 1 ∧ iter 125 30959585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3439954 ↔ P 30959585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 3439954 = iter 124 30959585 := by
  decide +kernel
/-- Cell 1 at j = 2986: u = 1 + 2986*4 = 11945, B = 6880402, arrivals 145/80. -/
theorem cell1_arrivals :
    iter 145 6880402 = 1 ∧ iter 80 61923617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6880402 ↔ P 61923617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6880402 ≠ iter k 61923617 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2986: u = 7 + 2986*8 = 23895, B = 13763602, arrivals 154/154. -/
theorem cell2_arrivals :
    iter 154 13763602 = 1 ∧ iter 154 123872417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13763602 ↔ P 123872417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 344. -/
theorem cell2_meet : iter 131 13763602 = iter 131 123872417 := by
  decide +kernel
/-- Cell 3 at j = 2986: u = 11 + 2986*16 = 47787, B = 27525394, arrivals 128/128. -/
theorem cell3_arrivals :
    iter 128 27525394 = 1 ∧ iter 128 247728545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27525394 ↔ P 247728545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 6621023. -/
theorem cell3_meet : iter 29 27525394 = iter 29 247728545 := by
  decide +kernel
/-- Cell 4 at j = 2986: u = 19 + 2986*32 = 95571, B = 55048978, arrivals 91/129. -/
theorem cell4_arrivals :
    iter 91 55048978 = 1 ∧ iter 129 495440801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55048978 ↔ P 495440801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 128, value 2. -/
theorem cell4_meet : iter 128 55048978 = iter 128 495440801 := by
  decide +kernel
/-- Cell 5 at j = 2986: u = 3 + 2986*64 = 191107, B = 110077714, arrivals 195/133. -/
theorem cell5_arrivals :
    iter 195 110077714 = 1 ∧ iter 133 990699425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110077714 ↔ P 990699425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 194, value 2. -/
theorem cell5_meet : iter 194 110077714 = iter 194 990699425 := by
  decide +kernel
/-- Cell 6 at j = 2986: u = 99 + 2986*128 = 382307, B = 220208914, arrivals 131/131. -/
theorem cell6_arrivals :
    iter 131 220208914 = 1 ∧ iter 131 1981880225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220208914 ↔ P 1981880225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 116, value 38. -/
theorem cell6_meet : iter 116 220208914 = iter 116 1981880225 := by
  decide +kernel
/-- Cell 7 at j = 2986: u = 35 + 2986*256 = 764451, B = 440323858, arrivals 151/132. -/
theorem cell7_arrivals :
    iter 151 440323858 = 1 ∧ iter 132 3962914721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440323858 ↔ P 3962914721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 440323858 ≠ iter k 3962914721 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2986: u = 419 + 2986*512 = 1529251, B = 880848658, arrivals 95/95. -/
theorem cell8_arrivals :
    iter 95 880848658 = 1 ∧ iter 95 7927637921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 880848658 ↔ P 7927637921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 223216580. -/
theorem cell8_meet : iter 21 880848658 = iter 21 7927637921 := by
  decide +kernel
/-- Cell 9 at j = 2986: u = 675 + 2986*1024 = 3058339, B = 1761603346, arrivals 134/134. -/
theorem cell9_arrivals :
    iter 134 1761603346 = 1 ∧ iter 134 15854430113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1761603346 ↔ P 15854430113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 95, value 31925. -/
theorem cell9_meet : iter 95 1761603346 = iter 95 15854430113 := by
  decide +kernel
/-- Cell 10 at j = 2986: u = 163 + 2986*2048 = 6115491, B = 3522522898, arrivals 154/135. -/
theorem cell10_arrivals :
    iter 154 3522522898 = 1 ∧ iter 135 31702706081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3522522898 ↔ P 31702706081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3522522898 ≠ iter k 31702706081 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2986: u = 1187 + 2986*4096 = 12231843, B = 7045541650, arrivals 155/90. -/
theorem cell11_arrivals :
    iter 155 7045541650 = 1 ∧ iter 90 63409874849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7045541650 ↔ P 63409874849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7045541650 ≠ iter k 63409874849 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2986: u = 7331 + 2986*8192 = 24468643, B = 14093938450, arrivals 164/194. -/
theorem cell12_arrivals :
    iter 164 14093938450 = 1 ∧ iter 194 126845446049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14093938450 ↔ P 126845446049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 14093938450 = iter 193 126845446049 := by
  decide +kernel
/-- Cell 13 at j = 2986: u = 3235 + 2986*16384 = 48925859, B = 28181294866, arrivals 165/233. -/
theorem cell13_arrivals :
    iter 165 28181294866 = 1 ∧ iter 233 253631653793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28181294866 ↔ P 253631653793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 232, value 2. -/
theorem cell13_meet : iter 232 28181294866 = iter 232 253631653793 := by
  decide +kernel
/-- Cell 14 at j = 2986: u = 11427 + 2986*32768 = 97856675, B = 56365444882, arrivals 104/166. -/
theorem cell14_arrivals :
    iter 104 56365444882 = 1 ∧ iter 166 507289003937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56365444882 ↔ P 507289003937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 165, value 2. -/
theorem cell14_meet : iter 165 56365444882 = iter 165 507289003937 := by
  decide +kernel
/-- Cell 16 at j = 2986: u = 27811 + 2986*131072 = 391408803, B = 225451470610, arrivals 141/141. -/
theorem cell16_arrivals :
    iter 141 225451470610 = 1 ∧ iter 141 2029063235489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225451470610 ↔ P 2029063235489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 188300747. -/
theorem cell16_meet : iter 34 225451470610 = iter 34 2029063235489 := by
  decide +kernel
/-- Cell 17 at j = 2986: u = 224419 + 2986*262144 = 782986403, B = 451000168210, arrivals 180/142. -/
theorem cell17_arrivals :
    iter 180 451000168210 = 1 ∧ iter 142 4059001513889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451000168210 ↔ P 4059001513889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 179, value 2. -/
theorem cell17_meet : iter 179 451000168210 = iter 179 4059001513889 := by
  decide +kernel
/-- Cell 18 at j = 2986: u = 93347 + 2986*524288 = 1565617315, B = 901795573522, arrivals 311/265. -/
theorem cell18_arrivals :
    iter 311 901795573522 = 1 ∧ iter 265 8116160161697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 901795573522 ↔ P 8116160161697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 310, value 2. -/
theorem cell18_meet : iter 310 901795573522 = iter 310 8116160161697 := by
  decide +kernel
/-- Cell 28 at j = 2986: u = 409824419 + 2986*452984832 = 1353022532771, B = 779340978876178, arrivals 251/213. -/
theorem cell28_arrivals :
    iter 251 779340978876178 = 1 ∧ iter 213 7014068809885601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 779340978876178 ↔ P 7014068809885601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 250, value 2. -/
theorem cell28_meet : iter 250 779340978876178 = iter 250 7014068809885601 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2986: [1, 7, 10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6880402 ≠ iter k 61923617 ∧
    iter k 440323858 ≠ iter k 3962914721 ∧
    iter k 3522522898 ≠ iter k 31702706081 ∧
    iter k 7045541650 ≠ iter k 63409874849 :=
  ⟨cell1_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ2986

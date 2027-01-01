set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2798.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2798, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2798 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2798.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2798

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










/-- Cell 0 at j = 2798: u = 0 + 2798*2 = 5596, B = 3223378, arrivals 193/155. -/
theorem cell0_arrivals :
    iter 193 3223378 = 1 ∧ iter 155 29010401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3223378 ↔ P 29010401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 192, value 2. -/
theorem cell0_meet : iter 192 3223378 = iter 192 29010401 := by
  decide +kernel
/-- Cell 1 at j = 2798: u = 1 + 2798*4 = 11193, B = 6447250, arrivals 137/156. -/
theorem cell1_arrivals :
    iter 137 6447250 = 1 ∧ iter 156 58025249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6447250 ↔ P 58025249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6447250 ≠ iter k 58025249 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2798: u = 7 + 2798*8 = 22391, B = 12897298, arrivals 157/195. -/
theorem cell2_arrivals :
    iter 157 12897298 = 1 ∧ iter 195 116075681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12897298 ↔ P 116075681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 194, value 2. -/
theorem cell2_meet : iter 194 12897298 = iter 194 116075681 := by
  decide +kernel
/-- Cell 3 at j = 2798: u = 11 + 2798*16 = 44779, B = 25792786, arrivals 166/104. -/
theorem cell3_arrivals :
    iter 166 25792786 = 1 ∧ iter 104 232135073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25792786 ↔ P 232135073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 165, value 2. -/
theorem cell3_meet : iter 165 25792786 = iter 165 232135073 := by
  decide +kernel
/-- Cell 4 at j = 2798: u = 19 + 2798*32 = 89555, B = 51583762, arrivals 159/140. -/
theorem cell4_arrivals :
    iter 159 51583762 = 1 ∧ iter 140 464253857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51583762 ↔ P 464253857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51583762 ≠ iter k 464253857 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2798: u = 3 + 2798*64 = 179075, B = 103147282, arrivals 87/225. -/
theorem cell5_arrivals :
    iter 87 103147282 = 1 ∧ iter 225 928325537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103147282 ↔ P 928325537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 224, value 2. -/
theorem cell5_meet : iter 224 103147282 = iter 224 928325537 := by
  decide +kernel
/-- Cell 6 at j = 2798: u = 99 + 2798*128 = 358243, B = 206348050, arrivals 199/169. -/
theorem cell6_arrivals :
    iter 199 206348050 = 1 ∧ iter 169 1857132449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206348050 ↔ P 1857132449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 198, value 2. -/
theorem cell6_meet : iter 198 206348050 = iter 198 1857132449 := by
  decide +kernel
/-- Cell 7 at j = 2798: u = 35 + 2798*256 = 716323, B = 412602130, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 412602130 = 1 ∧ iter 143 3713419169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412602130 ↔ P 3713419169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 64, value 13817. -/
theorem cell7_meet : iter 64 412602130 = iter 64 3713419169 := by
  decide +kernel
/-- Cell 8 at j = 2798: u = 419 + 2798*512 = 1432995, B = 825405202, arrivals 98/98. -/
theorem cell8_arrivals :
    iter 98 825405202 = 1 ∧ iter 98 7428646817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 825405202 ↔ P 7428646817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 92962937. -/
theorem cell8_meet : iter 19 825405202 = iter 19 7428646817 := by
  decide +kernel
/-- Cell 9 at j = 2798: u = 675 + 2798*1024 = 2865827, B = 1650716434, arrivals 172/172. -/
theorem cell9_arrivals :
    iter 172 1650716434 = 1 ∧ iter 172 14856447905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1650716434 ↔ P 14856447905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 35, value 18612524. -/
theorem cell9_meet : iter 35 1650716434 = iter 35 14856447905 := by
  decide +kernel
/-- Cell 10 at j = 2798: u = 163 + 2798*2048 = 5730467, B = 3300749074, arrivals 119/203. -/
theorem cell10_arrivals :
    iter 119 3300749074 = 1 ∧ iter 203 29706741665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3300749074 ↔ P 29706741665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 202, value 2. -/
theorem cell10_meet : iter 202 3300749074 = iter 202 29706741665 := by
  decide +kernel
/-- Cell 11 at j = 2798: u = 1187 + 2798*4096 = 11461795, B = 6601994002, arrivals 147/93. -/
theorem cell11_arrivals :
    iter 147 6601994002 = 1 ∧ iter 93 59417946017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6601994002 ↔ P 59417946017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 146, value 2. -/
theorem cell11_meet : iter 146 6601994002 = iter 146 59417946017 := by
  decide +kernel
/-- Cell 12 at j = 2798: u = 7331 + 2798*8192 = 22928547, B = 13206843154, arrivals 175/148. -/
theorem cell12_arrivals :
    iter 175 13206843154 = 1 ∧ iter 148 118861588385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13206843154 ↔ P 118861588385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13206843154 ≠ iter k 118861588385 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2798: u = 3235 + 2798*16384 = 45845667, B = 26407104274, arrivals 149/187. -/
theorem cell13_arrivals :
    iter 149 26407104274 = 1 ∧ iter 187 237663938465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26407104274 ↔ P 237663938465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 186, value 2. -/
theorem cell13_meet : iter 186 26407104274 = iter 186 237663938465 := by
  decide +kernel
/-- Cell 14 at j = 2798: u = 11427 + 2798*32768 = 91696291, B = 52817063698, arrivals 96/234. -/
theorem cell14_arrivals :
    iter 96 52817063698 = 1 ∧ iter 234 475353573281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52817063698 ↔ P 475353573281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 233, value 2. -/
theorem cell14_meet : iter 233 52817063698 = iter 233 475353573281 := by
  decide +kernel
/-- Cell 16 at j = 2798: u = 27811 + 2798*131072 = 366767267, B = 211257945874, arrivals 114/217. -/
theorem cell16_arrivals :
    iter 114 211257945874 = 1 ∧ iter 217 1901321512865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211257945874 ↔ P 1901321512865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 211257945874 ≠ iter k 1901321512865 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2798: u = 224419 + 2798*262144 = 733703331, B = 422613118738, arrivals 99/359. -/
theorem cell17_arrivals :
    iter 99 422613118738 = 1 ∧ iter 359 3803518068641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422613118738 ↔ P 3803518068641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 358, value 2. -/
theorem cell17_meet : iter 358 422613118738 = iter 358 3803518068641 := by
  decide +kernel
/-- Cell 18 at j = 2798: u = 93347 + 2798*524288 = 1467051171, B = 845021474578, arrivals 181/181. -/
theorem cell18_arrivals :
    iter 181 845021474578 = 1 ∧ iter 181 7605193271201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 845021474578 ↔ P 7605193271201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 65, value 42442229. -/
theorem cell18_meet : iter 65 845021474578 = iter 65 7605193271201 := by
  decide +kernel
/-- Cell 28 at j = 2798: u = 409824419 + 2798*452984832 = 1267861384355, B = 730288157388562, arrivals 216/216. -/
theorem cell28_arrivals :
    iter 216 730288157388562 = 1 ∧ iter 216 6572593416497057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 730288157388562 ↔ P 6572593416497057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 48, value 2198294301683. -/
theorem cell28_meet : iter 48 730288157388562 = iter 48 6572593416497057 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2798: [1, 4, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6447250 ≠ iter k 58025249 ∧
    iter k 51583762 ≠ iter k 464253857 ∧
    iter k 13206843154 ≠ iter k 118861588385 ∧
    iter k 211257945874 ≠ iter k 1901321512865 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2798

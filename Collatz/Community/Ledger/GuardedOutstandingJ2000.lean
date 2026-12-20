set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2000.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2000, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2000 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2000.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2000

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










/-- Cell 0 at j = 2000: u = 0 + 2000*2 = 4000, B = 2304082, arrivals 164/202. -/
theorem cell0_arrivals :
    iter 164 2304082 = 1 ∧ iter 202 20736737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2304082 ↔ P 20736737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 201, value 2. -/
theorem cell0_meet : iter 201 2304082 = iter 201 20736737 := by
  decide +kernel
/-- Cell 1 at j = 2000: u = 1 + 2000*4 = 8001, B = 4608658, arrivals 119/165. -/
theorem cell1_arrivals :
    iter 119 4608658 = 1 ∧ iter 165 41477921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4608658 ↔ P 41477921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 164, value 2. -/
theorem cell1_meet : iter 164 4608658 = iter 164 41477921 := by
  decide +kernel
/-- Cell 2 at j = 2000: u = 7 + 2000*8 = 16007, B = 9220114, arrivals 166/166. -/
theorem cell2_arrivals :
    iter 166 9220114 = 1 ∧ iter 166 82981025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9220114 ↔ P 82981025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 78, value 3341. -/
theorem cell2_meet : iter 78 9220114 = iter 78 82981025 := by
  decide +kernel
/-- Cell 3 at j = 2000: u = 11 + 2000*16 = 32011, B = 18438418, arrivals 124/167. -/
theorem cell3_arrivals :
    iter 124 18438418 = 1 ∧ iter 167 165945761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18438418 ↔ P 165945761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18438418 ≠ iter k 165945761 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2000: u = 19 + 2000*32 = 64019, B = 36875026, arrivals 149/168. -/
theorem cell4_arrivals :
    iter 149 36875026 = 1 ∧ iter 168 331875233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36875026 ↔ P 331875233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 36875026 ≠ iter k 331875233 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2000: u = 3 + 2000*64 = 128003, B = 73729810, arrivals 77/77. -/
theorem cell5_arrivals :
    iter 77 73729810 = 1 ∧ iter 77 663568289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73729810 ↔ P 663568289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 39, value 51959. -/
theorem cell5_meet : iter 39 73729810 = iter 39 663568289 := by
  decide +kernel
/-- Cell 6 at j = 2000: u = 99 + 2000*128 = 256099, B = 147513106, arrivals 127/127. -/
theorem cell6_arrivals :
    iter 127 147513106 = 1 ∧ iter 127 1327617953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147513106 ↔ P 1327617953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 65, value 66683. -/
theorem cell6_meet : iter 65 147513106 = iter 65 1327617953 := by
  decide +kernel
/-- Cell 7 at j = 2000: u = 35 + 2000*256 = 512035, B = 294932242, arrivals 171/171. -/
theorem cell7_arrivals :
    iter 171 294932242 = 1 ∧ iter 171 2654390177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294932242 ↔ P 2654390177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 29526527. -/
theorem cell7_meet : iter 16 294932242 = iter 16 2654390177 := by
  decide +kernel
/-- Cell 8 at j = 2000: u = 419 + 2000*512 = 1024419, B = 590065426, arrivals 153/153. -/
theorem cell8_arrivals :
    iter 153 590065426 = 1 ∧ iter 153 5310588833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590065426 ↔ P 5310588833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 44304878. -/
theorem cell8_meet : iter 18 590065426 = iter 18 5310588833 := by
  decide +kernel
/-- Cell 9 at j = 2000: u = 675 + 2000*1024 = 2048675, B = 1180036882, arrivals 81/173. -/
theorem cell9_arrivals :
    iter 81 1180036882 = 1 ∧ iter 173 10620331937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1180036882 ↔ P 10620331937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 172, value 2. -/
theorem cell9_meet : iter 172 1180036882 = iter 172 10620331937 := by
  decide +kernel
/-- Cell 10 at j = 2000: u = 163 + 2000*2048 = 4096163, B = 2359389970, arrivals 155/131. -/
theorem cell10_arrivals :
    iter 155 2359389970 = 1 ∧ iter 131 21234509729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2359389970 ↔ P 21234509729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 154, value 2. -/
theorem cell10_meet : iter 154 2359389970 = iter 154 21234509729 := by
  decide +kernel
/-- Cell 11 at j = 2000: u = 1187 + 2000*4096 = 8193187, B = 4719275794, arrivals 175/156. -/
theorem cell11_arrivals :
    iter 175 4719275794 = 1 ∧ iter 156 42473482145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4719275794 ↔ P 42473482145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4719275794 ≠ iter k 42473482145 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2000: u = 7331 + 2000*8192 = 16391331, B = 9441406738, arrivals 176/203. -/
theorem cell12_arrivals :
    iter 176 9441406738 = 1 ∧ iter 203 84972660641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9441406738 ↔ P 84972660641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9441406738 ≠ iter k 84972660641 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2000: u = 3235 + 2000*16384 = 32771235, B = 18876231442, arrivals 166/134. -/
theorem cell13_arrivals :
    iter 166 18876231442 = 1 ∧ iter 134 169886082977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18876231442 ↔ P 169886082977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 165, value 2. -/
theorem cell13_meet : iter 165 18876231442 = iter 165 169886082977 := by
  decide +kernel
/-- Cell 14 at j = 2000: u = 11427 + 2000*32768 = 65547427, B = 37755318034, arrivals 197/219. -/
theorem cell14_arrivals :
    iter 197 37755318034 = 1 ∧ iter 219 339797862305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37755318034 ↔ P 339797862305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 218, value 2. -/
theorem cell14_meet : iter 218 37755318034 = iter 218 339797862305 := by
  decide +kernel
/-- Cell 16 at j = 2000: u = 27811 + 2000*131072 = 262171811, B = 151010963218, arrivals 169/310. -/
theorem cell16_arrivals :
    iter 169 151010963218 = 1 ∧ iter 310 1359098668961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151010963218 ↔ P 1359098668961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 151010963218 ≠ iter k 1359098668961 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2000: u = 224419 + 2000*262144 = 524512419, B = 302119153426, arrivals 143/181. -/
theorem cell17_arrivals :
    iter 143 302119153426 = 1 ∧ iter 181 2719072380833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302119153426 ↔ P 2719072380833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 180, value 2. -/
theorem cell17_meet : iter 180 302119153426 = iter 180 2719072380833 := by
  decide +kernel
/-- Cell 18 at j = 2000: u = 93347 + 2000*524288 = 1048669347, B = 604033543954, arrivals 117/228. -/
theorem cell18_arrivals :
    iter 117 604033543954 = 1 ∧ iter 228 5436301895585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604033543954 ↔ P 5436301895585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 604033543954 ≠ iter k 5436301895585 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2000: u = 409824419 + 2000*452984832 = 906379488419, B = 522074585329426, arrivals 160/206. -/
theorem cell28_arrivals :
    iter 160 522074585329426 = 1 ∧ iter 206 4698671267964833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522074585329426 ↔ P 4698671267964833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 205, value 2. -/
theorem cell28_meet : iter 205 522074585329426 = iter 205 4698671267964833 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2000: [3, 4, 11, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18438418 ≠ iter k 165945761 ∧
    iter k 36875026 ≠ iter k 331875233 ∧
    iter k 4719275794 ≠ iter k 42473482145 ∧
    iter k 9441406738 ≠ iter k 84972660641 ∧
    iter k 151010963218 ≠ iter k 1359098668961 ∧
    iter k 604033543954 ≠ iter k 5436301895585 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2000

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4013.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4013, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4013 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4013.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4013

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










/-- Cell 0 at j = 4013: u = 0 + 4013*2 = 8026, B = 4623058, arrivals 54/108. -/
theorem cell0_arrivals :
    iter 54 4623058 = 1 ∧ iter 108 41607521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4623058 ↔ P 41607521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 107, value 2. -/
theorem cell0_meet : iter 107 4623058 = iter 107 41607521 := by
  decide +kernel
/-- Cell 1 at j = 4013: u = 1 + 4013*4 = 16053, B = 9246610, arrivals 128/90. -/
theorem cell1_arrivals :
    iter 128 9246610 = 1 ∧ iter 90 83219489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9246610 ↔ P 83219489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 127, value 2. -/
theorem cell1_meet : iter 127 9246610 = iter 127 83219489 := by
  decide +kernel
/-- Cell 2 at j = 4013: u = 7 + 4013*8 = 32111, B = 18496018, arrivals 140/110. -/
theorem cell2_arrivals :
    iter 140 18496018 = 1 ∧ iter 110 166464161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18496018 ↔ P 166464161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 18496018 = iter 139 166464161 := by
  decide +kernel
/-- Cell 3 at j = 4013: u = 11 + 4013*16 = 64219, B = 36990226, arrivals 130/111. -/
theorem cell3_arrivals :
    iter 130 36990226 = 1 ∧ iter 111 332912033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36990226 ↔ P 332912033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36990226 ≠ iter k 332912033 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4013: u = 19 + 4013*32 = 128435, B = 73978642, arrivals 74/158. -/
theorem cell4_arrivals :
    iter 74 73978642 = 1 ∧ iter 158 665807777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73978642 ↔ P 665807777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 157, value 2. -/
theorem cell4_meet : iter 157 73978642 = iter 157 665807777 := by
  decide +kernel
/-- Cell 5 at j = 4013: u = 3 + 4013*64 = 256835, B = 147937042, arrivals 189/132. -/
theorem cell5_arrivals :
    iter 189 147937042 = 1 ∧ iter 132 1331433377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147937042 ↔ P 1331433377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 147937042 ≠ iter k 1331433377 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4013: u = 99 + 4013*128 = 513763, B = 295927570, arrivals 144/114. -/
theorem cell6_arrivals :
    iter 144 295927570 = 1 ∧ iter 114 2663348129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295927570 ↔ P 2663348129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 143, value 2. -/
theorem cell6_meet : iter 143 295927570 = iter 143 2663348129 := by
  decide +kernel
/-- Cell 7 at j = 4013: u = 35 + 4013*256 = 1027363, B = 591761170, arrivals 134/145. -/
theorem cell7_arrivals :
    iter 134 591761170 = 1 ∧ iter 145 5325850529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591761170 ↔ P 5325850529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 591761170 ≠ iter k 5325850529 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4013: u = 419 + 4013*512 = 2055075, B = 1183723282, arrivals 303/146. -/
theorem cell8_arrivals :
    iter 303 1183723282 = 1 ∧ iter 146 10653509537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1183723282 ↔ P 10653509537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1183723282 ≠ iter k 10653509537 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4013: u = 675 + 4013*1024 = 4109987, B = 2367352594, arrivals 247/117. -/
theorem cell9_arrivals :
    iter 247 2367352594 = 1 ∧ iter 117 21306173345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2367352594 ↔ P 21306173345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 246, value 2. -/
theorem cell9_meet : iter 246 2367352594 = iter 246 21306173345 := by
  decide +kernel
/-- Cell 10 at j = 4013: u = 163 + 4013*2048 = 8218787, B = 4734021394, arrivals 164/164. -/
theorem cell10_arrivals :
    iter 164 4734021394 = 1 ∧ iter 164 42606192545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4734021394 ↔ P 42606192545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 68, value 89165. -/
theorem cell10_meet : iter 68 4734021394 = iter 68 42606192545 := by
  decide +kernel
/-- Cell 11 at j = 4013: u = 1187 + 4013*4096 = 16438435, B = 9468538642, arrivals 138/133. -/
theorem cell11_arrivals :
    iter 138 9468538642 = 1 ∧ iter 133 85216847777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9468538642 ↔ P 85216847777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9468538642 ≠ iter k 85216847777 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4013: u = 7331 + 4013*8192 = 32881827, B = 18939932434, arrivals 166/166. -/
theorem cell12_arrivals :
    iter 166 18939932434 = 1 ∧ iter 166 170459391905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18939932434 ↔ P 170459391905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 89, value 30134. -/
theorem cell12_meet : iter 89 18939932434 = iter 89 170459391905 := by
  decide +kernel
/-- Cell 13 at j = 4013: u = 3235 + 4013*16384 = 65752227, B = 37873282834, arrivals 83/224. -/
theorem cell13_arrivals :
    iter 83 37873282834 = 1 ∧ iter 224 340859545505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37873282834 ↔ P 340859545505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37873282834 ≠ iter k 340859545505 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4013: u = 11427 + 4013*32768 = 131509411, B = 75749420818, arrivals 263/206. -/
theorem cell14_arrivals :
    iter 263 75749420818 = 1 ∧ iter 206 681744787361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75749420818 ↔ P 681744787361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 75749420818 ≠ iter k 681744787361 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4013: u = 27811 + 4013*131072 = 526019747, B = 302987374354, arrivals 105/138. -/
theorem cell16_arrivals :
    iter 105 302987374354 = 1 ∧ iter 138 2726886369185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302987374354 ↔ P 2726886369185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 302987374354 ≠ iter k 2726886369185 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4013: u = 224419 + 4013*262144 = 1052208291, B = 606071975698, arrivals 139/255. -/
theorem cell17_arrivals :
    iter 139 606071975698 = 1 ∧ iter 255 5454647781281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606071975698 ↔ P 5454647781281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 254, value 2. -/
theorem cell17_meet : iter 254 606071975698 = iter 254 5454647781281 := by
  decide +kernel
/-- Cell 18 at j = 4013: u = 93347 + 4013*524288 = 2104061091, B = 1211939188498, arrivals 172/172. -/
theorem cell18_arrivals :
    iter 172 1211939188498 = 1 ∧ iter 172 10907452696481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1211939188498 ↔ P 10907452696481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 76, value 2407502. -/
theorem cell18_meet : iter 76 1211939188498 = iter 76 10907452696481 := by
  decide +kernel
/-- Cell 28 at j = 4013: u = 409824419 + 4013*452984832 = 1818237955235, B = 1047305062215442, arrivals 161/253. -/
theorem cell28_arrivals :
    iter 161 1047305062215442 = 1 ∧ iter 253 9425745559938977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1047305062215442 ↔ P 9425745559938977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 252, value 2. -/
theorem cell28_meet : iter 252 1047305062215442 = iter 252 9425745559938977 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 4013: [3, 5, 7, 8, 11, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 36990226 ≠ iter k 332912033 ∧
    iter k 147937042 ≠ iter k 1331433377 ∧
    iter k 591761170 ≠ iter k 5325850529 ∧
    iter k 1183723282 ≠ iter k 10653509537 ∧
    iter k 9468538642 ≠ iter k 85216847777 ∧
    iter k 37873282834 ≠ iter k 340859545505 ∧
    iter k 75749420818 ≠ iter k 681744787361 ∧
    iter k 302987374354 ≠ iter k 2726886369185 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ4013

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2616.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2616, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2616 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2616.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2616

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










/-- Cell 0 at j = 2616: u = 0 + 2616*2 = 5232, B = 3013714, arrivals 166/166. -/
theorem cell0_arrivals :
    iter 166 3013714 = 1 ∧ iter 166 27123425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3013714 ↔ P 27123425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 89, value 389. -/
theorem cell0_meet : iter 89 3013714 = iter 89 27123425 := by
  decide +kernel
/-- Cell 1 at j = 2616: u = 1 + 2616*4 = 10465, B = 6027922, arrivals 167/167. -/
theorem cell1_arrivals :
    iter 167 6027922 = 1 ∧ iter 167 54251297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6027922 ↔ P 54251297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 19, value 678908. -/
theorem cell1_meet : iter 19 6027922 = iter 19 54251297 := by
  decide +kernel
/-- Cell 2 at j = 2616: u = 7 + 2616*8 = 20935, B = 12058642, arrivals 95/95. -/
theorem cell2_arrivals :
    iter 95 12058642 = 1 ∧ iter 95 108527777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12058642 ↔ P 108527777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 66, value 911. -/
theorem cell2_meet : iter 66 12058642 = iter 66 108527777 := by
  decide +kernel
/-- Cell 3 at j = 2616: u = 11 + 2616*16 = 41867, B = 24115474, arrivals 150/96. -/
theorem cell3_arrivals :
    iter 150 24115474 = 1 ∧ iter 96 217039265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24115474 ↔ P 217039265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 149, value 2. -/
theorem cell3_meet : iter 149 24115474 = iter 149 217039265 := by
  decide +kernel
/-- Cell 4 at j = 2616: u = 19 + 2616*32 = 83731, B = 48229138, arrivals 189/189. -/
theorem cell4_arrivals :
    iter 189 48229138 = 1 ∧ iter 189 434062241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48229138 ↔ P 434062241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 28, value 2578034. -/
theorem cell4_meet : iter 28 48229138 = iter 28 434062241 := by
  decide +kernel
/-- Cell 5 at j = 2616: u = 3 + 2616*64 = 167427, B = 96438034, arrivals 133/114. -/
theorem cell5_arrivals :
    iter 133 96438034 = 1 ∧ iter 114 867942305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96438034 ↔ P 867942305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 96438034 ≠ iter k 867942305 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2616: u = 99 + 2616*128 = 334947, B = 192929554, arrivals 99/256. -/
theorem cell6_arrivals :
    iter 99 192929554 = 1 ∧ iter 256 1736365985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192929554 ↔ P 1736365985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 192929554 ≠ iter k 1736365985 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2616: u = 35 + 2616*256 = 669731, B = 385765138, arrivals 173/173. -/
theorem cell7_arrivals :
    iter 173 385765138 = 1 ∧ iter 173 3471886241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385765138 ↔ P 3471886241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 38620073. -/
theorem cell7_meet : iter 16 385765138 = iter 16 3471886241 := by
  decide +kernel
/-- Cell 8 at j = 2616: u = 419 + 2616*512 = 1339811, B = 771731218, arrivals 174/174. -/
theorem cell8_arrivals :
    iter 174 771731218 = 1 ∧ iter 174 6945580961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 771731218 ↔ P 6945580961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 57945197. -/
theorem cell8_meet : iter 18 771731218 = iter 18 6945580961 := by
  decide +kernel
/-- Cell 9 at j = 2616: u = 675 + 2616*1024 = 2679459, B = 1543368466, arrivals 213/102. -/
theorem cell9_arrivals :
    iter 213 1543368466 = 1 ∧ iter 102 13890316193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1543368466 ↔ P 13890316193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1543368466 ≠ iter k 13890316193 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2616: u = 163 + 2616*2048 = 5357731, B = 3086053138, arrivals 157/260. -/
theorem cell10_arrivals :
    iter 157 3086053138 = 1 ∧ iter 260 27774478241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3086053138 ↔ P 27774478241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3086053138 ≠ iter k 27774478241 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2616: u = 1187 + 2616*4096 = 10716323, B = 6172602130, arrivals 139/104. -/
theorem cell11_arrivals :
    iter 139 6172602130 = 1 ∧ iter 104 55553419169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6172602130 ↔ P 55553419169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6172602130 ≠ iter k 55553419169 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2616: u = 7331 + 2616*8192 = 21437603, B = 12348059410, arrivals 124/105. -/
theorem cell12_arrivals :
    iter 124 12348059410 = 1 ∧ iter 105 111132534689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12348059410 ↔ P 111132534689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12348059410 ≠ iter k 111132534689 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2616: u = 3235 + 2616*16384 = 42863779, B = 24689536786, arrivals 179/160. -/
theorem cell13_arrivals :
    iter 179 24689536786 = 1 ∧ iter 160 222205831073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24689536786 ↔ P 222205831073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24689536786 ≠ iter k 222205831073 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2616: u = 11427 + 2616*32768 = 85732515, B = 49381928722, arrivals 134/175. -/
theorem cell14_arrivals :
    iter 134 49381928722 = 1 ∧ iter 175 444437358497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49381928722 ↔ P 444437358497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 49381928722 ≠ iter k 444437358497 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2616: u = 27811 + 2616*131072 = 342912163, B = 197517405970, arrivals 125/166. -/
theorem cell16_arrivals :
    iter 125 197517405970 = 1 ∧ iter 166 1777656653729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197517405970 ↔ P 1777656653729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 197517405970 ≠ iter k 1777656653729 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2616: u = 224419 + 2616*262144 = 685993123, B = 395132038930, arrivals 221/229. -/
theorem cell17_arrivals :
    iter 221 395132038930 = 1 ∧ iter 229 3556188350369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395132038930 ↔ P 3556188350369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 228, value 2. -/
theorem cell17_meet : iter 228 395132038930 = iter 228 3556188350369 := by
  decide +kernel
/-- Cell 18 at j = 2616: u = 93347 + 2616*524288 = 1371630755, B = 790059314962, arrivals 165/168. -/
theorem cell18_arrivals :
    iter 165 790059314962 = 1 ∧ iter 168 7110533834657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 790059314962 ↔ P 7110533834657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 790059314962 ≠ iter k 7110533834657 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2616: u = 409824419 + 2616*452984832 = 1185418144931, B = 682800851480338, arrivals 181/208. -/
theorem cell28_arrivals :
    iter 181 682800851480338 = 1 ∧ iter 208 6145207663323041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 682800851480338 ↔ P 6145207663323041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 682800851480338 ≠ iter k 6145207663323041 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 2616: [5, 6, 9, 10, 11, 12, 13, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 96438034 ≠ iter k 867942305 ∧
    iter k 192929554 ≠ iter k 1736365985 ∧
    iter k 1543368466 ≠ iter k 13890316193 ∧
    iter k 3086053138 ≠ iter k 27774478241 ∧
    iter k 6172602130 ≠ iter k 55553419169 ∧
    iter k 12348059410 ≠ iter k 111132534689 ∧
    iter k 24689536786 ≠ iter k 222205831073 ∧
    iter k 49381928722 ≠ iter k 444437358497 ∧
    iter k 197517405970 ≠ iter k 1777656653729 ∧
    iter k 790059314962 ≠ iter k 7110533834657 ∧
    iter k 682800851480338 ≠ iter k 6145207663323041 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2616

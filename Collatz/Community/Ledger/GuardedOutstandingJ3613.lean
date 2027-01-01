set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3613.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3613, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3613 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3613.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3613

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










/-- Cell 0 at j = 3613: u = 0 + 3613*2 = 7226, B = 4162258, arrivals 92/195. -/
theorem cell0_arrivals :
    iter 92 4162258 = 1 ∧ iter 195 37460321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4162258 ↔ P 37460321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4162258 ≠ iter k 37460321 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3613: u = 1 + 3613*4 = 14453, B = 8325010, arrivals 150/234. -/
theorem cell1_arrivals :
    iter 150 8325010 = 1 ∧ iter 234 74925089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8325010 ↔ P 74925089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 233, value 2. -/
theorem cell1_meet : iter 233 8325010 = iter 233 74925089 := by
  decide +kernel
/-- Cell 2 at j = 3613: u = 7 + 3613*8 = 28911, B = 16652818, arrivals 94/94. -/
theorem cell2_arrivals :
    iter 94 16652818 = 1 ∧ iter 94 149875361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16652818 ↔ P 149875361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 34, value 375536. -/
theorem cell2_meet : iter 34 16652818 = iter 34 149875361 := by
  decide +kernel
/-- Cell 3 at j = 3613: u = 11 + 3613*16 = 57819, B = 33303826, arrivals 160/198. -/
theorem cell3_arrivals :
    iter 160 33303826 = 1 ∧ iter 198 299734433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33303826 ↔ P 299734433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 197, value 2. -/
theorem cell3_meet : iter 197 33303826 = iter 197 299734433 := by
  decide +kernel
/-- Cell 4 at j = 3613: u = 19 + 3613*32 = 115635, B = 66605842, arrivals 110/134. -/
theorem cell4_arrivals :
    iter 110 66605842 = 1 ∧ iter 134 599452577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66605842 ↔ P 599452577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 66605842 = iter 133 599452577 := by
  decide +kernel
/-- Cell 5 at j = 3613: u = 3 + 3613*64 = 231235, B = 133191442, arrivals 200/200. -/
theorem cell5_arrivals :
    iter 200 133191442 = 1 ∧ iter 200 1198722977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133191442 ↔ P 1198722977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 34, value 81096635. -/
theorem cell5_meet : iter 34 133191442 = iter 34 1198722977 := by
  decide +kernel
/-- Cell 6 at j = 3613: u = 99 + 3613*128 = 462563, B = 266436370, arrivals 155/136. -/
theorem cell6_arrivals :
    iter 155 266436370 = 1 ∧ iter 136 2397927329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266436370 ↔ P 2397927329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 266436370 ≠ iter k 2397927329 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3613: u = 35 + 3613*256 = 924963, B = 532778770, arrivals 137/129. -/
theorem cell7_arrivals :
    iter 137 532778770 = 1 ∧ iter 129 4795008929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532778770 ↔ P 4795008929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 136, value 2. -/
theorem cell7_meet : iter 136 532778770 = iter 136 4795008929 := by
  decide +kernel
/-- Cell 8 at j = 3613: u = 419 + 3613*512 = 1850275, B = 1065758482, arrivals 165/168. -/
theorem cell8_arrivals :
    iter 165 1065758482 = 1 ∧ iter 168 9591826337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1065758482 ↔ P 9591826337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1065758482 ≠ iter k 9591826337 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3613: u = 675 + 3613*1024 = 3700387, B = 2131422994, arrivals 169/169. -/
theorem cell9_arrivals :
    iter 169 2131422994 = 1 ∧ iter 169 19182806945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2131422994 ↔ P 19182806945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 71, value 45164. -/
theorem cell9_meet : iter 71 2131422994 = iter 71 19182806945 := by
  decide +kernel
/-- Cell 10 at j = 3613: u = 163 + 3613*2048 = 7399587, B = 4262162194, arrivals 148/243. -/
theorem cell10_arrivals :
    iter 148 4262162194 = 1 ∧ iter 243 38359459745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4262162194 ↔ P 38359459745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4262162194 ≠ iter k 38359459745 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3613: u = 1187 + 3613*4096 = 14800035, B = 8524820242, arrivals 244/168. -/
theorem cell11_arrivals :
    iter 244 8524820242 = 1 ∧ iter 168 76723382177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8524820242 ↔ P 76723382177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 243, value 2. -/
theorem cell11_meet : iter 243 8524820242 = iter 243 76723382177 := by
  decide +kernel
/-- Cell 12 at j = 3613: u = 7331 + 3613*8192 = 29605027, B = 17052495634, arrivals 226/207. -/
theorem cell12_arrivals :
    iter 226 17052495634 = 1 ∧ iter 207 153472460705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17052495634 ↔ P 153472460705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17052495634 ≠ iter k 153472460705 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3613: u = 3235 + 3613*16384 = 59198627, B = 34098409234, arrivals 170/208. -/
theorem cell13_arrivals :
    iter 170 34098409234 = 1 ∧ iter 208 306885683105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34098409234 ↔ P 306885683105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 207, value 2. -/
theorem cell13_meet : iter 207 34098409234 = iter 207 306885683105 := by
  decide +kernel
/-- Cell 14 at j = 3613: u = 11427 + 3613*32768 = 118402211, B = 68199673618, arrivals 217/217. -/
theorem cell14_arrivals :
    iter 217 68199673618 = 1 ∧ iter 217 613797062561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68199673618 ↔ P 613797062561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 122, value 10702631. -/
theorem cell14_meet : iter 122 68199673618 = iter 122 613797062561 := by
  decide +kernel
/-- Cell 16 at j = 3613: u = 27811 + 3613*131072 = 473590947, B = 272788385554, arrivals 173/249. -/
theorem cell16_arrivals :
    iter 173 272788385554 = 1 ∧ iter 249 2455095469985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272788385554 ↔ P 2455095469985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 248, value 2. -/
theorem cell16_meet : iter 248 272788385554 = iter 248 2455095469985 := by
  decide +kernel
/-- Cell 17 at j = 3613: u = 224419 + 3613*262144 = 947350691, B = 545673998098, arrivals 212/193. -/
theorem cell17_arrivals :
    iter 212 545673998098 = 1 ∧ iter 193 4911065982881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545673998098 ↔ P 4911065982881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 545673998098 ≠ iter k 4911065982881 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3613: u = 93347 + 3613*524288 = 1894345891, B = 1091143233298, arrivals 213/232. -/
theorem cell18_arrivals :
    iter 213 1091143233298 = 1 ∧ iter 232 9820289099681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1091143233298 ↔ P 9820289099681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1091143233298 ≠ iter k 9820289099681 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3613: u = 409824419 + 3613*452984832 = 1637044022435, B = 942937356922642, arrivals 237/237. -/
theorem cell28_arrivals :
    iter 237 942937356922642 = 1 ∧ iter 237 8486436212303777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 942937356922642 ↔ P 8486436212303777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 59, value 12473461046. -/
theorem cell28_meet : iter 59 942937356922642 = iter 59 8486436212303777 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3613: [0, 6, 8, 10, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4162258 ≠ iter k 37460321 ∧
    iter k 266436370 ≠ iter k 2397927329 ∧
    iter k 1065758482 ≠ iter k 9591826337 ∧
    iter k 4262162194 ≠ iter k 38359459745 ∧
    iter k 17052495634 ≠ iter k 153472460705 ∧
    iter k 545673998098 ≠ iter k 4911065982881 ∧
    iter k 1091143233298 ≠ iter k 9820289099681 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3613

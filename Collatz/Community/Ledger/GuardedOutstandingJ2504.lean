set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2504.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2504, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2504 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2504.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2504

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










/-- Cell 0 at j = 2504: u = 0 + 2504*2 = 5008, B = 2884690, arrivals 66/101. -/
theorem cell0_arrivals :
    iter 66 2884690 = 1 ∧ iter 101 25962209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2884690 ↔ P 25962209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2884690 ≠ iter k 25962209 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2504: u = 1 + 2504*4 = 10017, B = 5769874, arrivals 56/140. -/
theorem cell1_arrivals :
    iter 56 5769874 = 1 ∧ iter 140 51928865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5769874 ↔ P 51928865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 139, value 2. -/
theorem cell1_meet : iter 139 5769874 = iter 139 51928865 := by
  decide +kernel
/-- Cell 2 at j = 2504: u = 7 + 2504*8 = 20039, B = 11542546, arrivals 152/141. -/
theorem cell2_arrivals :
    iter 152 11542546 = 1 ∧ iter 141 103882913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11542546 ↔ P 103882913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11542546 ≠ iter k 103882913 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2504: u = 11 + 2504*16 = 40075, B = 23083282, arrivals 153/142. -/
theorem cell3_arrivals :
    iter 153 23083282 = 1 ∧ iter 142 207749537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23083282 ↔ P 207749537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23083282 ≠ iter k 207749537 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2504: u = 19 + 2504*32 = 80147, B = 46164754, arrivals 54/116. -/
theorem cell4_arrivals :
    iter 54 46164754 = 1 ∧ iter 116 415482785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46164754 ↔ P 415482785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 115, value 2. -/
theorem cell4_meet : iter 115 46164754 = iter 115 415482785 := by
  decide +kernel
/-- Cell 5 at j = 2504: u = 3 + 2504*64 = 160259, B = 92309266, arrivals 228/106. -/
theorem cell5_arrivals :
    iter 228 92309266 = 1 ∧ iter 106 830783393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92309266 ↔ P 830783393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 227, value 2. -/
theorem cell5_meet : iter 227 92309266 = iter 227 830783393 := by
  decide +kernel
/-- Cell 6 at j = 2504: u = 99 + 2504*128 = 320611, B = 184672018, arrivals 91/164. -/
theorem cell6_arrivals :
    iter 91 184672018 = 1 ∧ iter 164 1662048161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184672018 ↔ P 1662048161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 184672018 ≠ iter k 1662048161 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2504: u = 35 + 2504*256 = 641059, B = 369250066, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 369250066 = 1 ∧ iter 119 3323250593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369250066 ↔ P 3323250593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 36966701. -/
theorem cell7_meet : iter 16 369250066 = iter 16 3323250593 := by
  decide +kernel
/-- Cell 8 at j = 2504: u = 419 + 2504*512 = 1282467, B = 738701074, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 738701074 = 1 ∧ iter 166 6648309665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 738701074 ↔ P 6648309665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 55465139. -/
theorem cell8_meet : iter 18 738701074 = iter 18 6648309665 := by
  decide +kernel
/-- Cell 9 at j = 2504: u = 675 + 2504*1024 = 2564771, B = 1477308178, arrivals 167/129. -/
theorem cell9_arrivals :
    iter 167 1477308178 = 1 ∧ iter 129 13295773601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1477308178 ↔ P 13295773601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 166, value 2. -/
theorem cell9_meet : iter 166 1477308178 = iter 166 13295773601 := by
  decide +kernel
/-- Cell 10 at j = 2504: u = 163 + 2504*2048 = 5128355, B = 2953932562, arrivals 111/195. -/
theorem cell10_arrivals :
    iter 111 2953932562 = 1 ∧ iter 195 26585393057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2953932562 ↔ P 26585393057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 194, value 2. -/
theorem cell10_meet : iter 194 2953932562 = iter 194 26585393057 := by
  decide +kernel
/-- Cell 11 at j = 2504: u = 1187 + 2504*4096 = 10257571, B = 5908360978, arrivals 169/145. -/
theorem cell11_arrivals :
    iter 169 5908360978 = 1 ∧ iter 145 53175248801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5908360978 ↔ P 53175248801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 168, value 2. -/
theorem cell11_meet : iter 168 5908360978 = iter 168 53175248801 := by
  decide +kernel
/-- Cell 12 at j = 2504: u = 7331 + 2504*8192 = 20520099, B = 11819577106, arrivals 113/146. -/
theorem cell12_arrivals :
    iter 113 11819577106 = 1 ∧ iter 146 106376193953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11819577106 ↔ P 106376193953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11819577106 ≠ iter k 106376193953 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2504: u = 3235 + 2504*16384 = 41028771, B = 23632572178, arrivals 179/320. -/
theorem cell13_arrivals :
    iter 179 23632572178 = 1 ∧ iter 320 212693149601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23632572178 ↔ P 212693149601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23632572178 ≠ iter k 212693149601 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2504: u = 11427 + 2504*32768 = 82062499, B = 47267999506, arrivals 172/172. -/
theorem cell14_arrivals :
    iter 172 47267999506 = 1 ∧ iter 172 425411995553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47267999506 ↔ P 425411995553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 45, value 4684277. -/
theorem cell14_meet : iter 45 47267999506 = iter 45 425411995553 := by
  decide +kernel
/-- Cell 16 at j = 2504: u = 27811 + 2504*131072 = 328232099, B = 189061689106, arrivals 182/239. -/
theorem cell16_arrivals :
    iter 182 189061689106 = 1 ∧ iter 239 1701555201953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189061689106 ↔ P 1701555201953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 189061689106 ≠ iter k 1701555201953 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2504: u = 224419 + 2504*262144 = 656632995, B = 378220605202, arrivals 167/151. -/
theorem cell17_arrivals :
    iter 167 378220605202 = 1 ∧ iter 151 3403985446817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378220605202 ↔ P 3403985446817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 166, value 2. -/
theorem cell17_meet : iter 166 378220605202 = iter 166 3403985446817 := by
  decide +kernel
/-- Cell 18 at j = 2504: u = 93347 + 2504*524288 = 1312910499, B = 756236447506, arrivals 138/138. -/
theorem cell18_arrivals :
    iter 138 756236447506 = 1 ∧ iter 138 6806128027553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 756236447506 ↔ P 6806128027553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 73, value 445115. -/
theorem cell18_meet : iter 73 756236447506 = iter 73 6806128027553 := by
  decide +kernel
/-- Cell 28 at j = 2504: u = 409824419 + 2504*452984832 = 1134683843747, B = 653577893998354, arrivals 227/227. -/
theorem cell28_arrivals :
    iter 227 653577893998354 = 1 ∧ iter 227 5882201045985185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 653577893998354 ↔ P 5882201045985185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 204704594615. -/
theorem cell28_meet : iter 37 653577893998354 = iter 37 5882201045985185 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2504: [0, 2, 3, 6, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2884690 ≠ iter k 25962209 ∧
    iter k 11542546 ≠ iter k 103882913 ∧
    iter k 23083282 ≠ iter k 207749537 ∧
    iter k 184672018 ≠ iter k 1662048161 ∧
    iter k 11819577106 ≠ iter k 106376193953 ∧
    iter k 23632572178 ≠ iter k 212693149601 ∧
    iter k 189061689106 ≠ iter k 1701555201953 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2504

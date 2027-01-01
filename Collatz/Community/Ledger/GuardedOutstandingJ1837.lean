set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1837.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1837, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1837 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1837.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1837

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










/-- Cell 0 at j = 1837: u = 0 + 1837*2 = 3674, B = 2116306, arrivals 175/129. -/
theorem cell0_arrivals :
    iter 175 2116306 = 1 ∧ iter 129 19046753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2116306 ↔ P 19046753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 174, value 2. -/
theorem cell0_meet : iter 174 2116306 = iter 174 19046753 := by
  decide +kernel
/-- Cell 1 at j = 1837: u = 1 + 1837*4 = 7349, B = 4233106, arrivals 157/119. -/
theorem cell1_arrivals :
    iter 157 4233106 = 1 ∧ iter 119 38097953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4233106 ↔ P 38097953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 156, value 2. -/
theorem cell1_meet : iter 156 4233106 = iter 156 38097953 := by
  decide +kernel
/-- Cell 2 at j = 1837: u = 7 + 1837*8 = 14703, B = 8469010, arrivals 101/177. -/
theorem cell2_arrivals :
    iter 101 8469010 = 1 ∧ iter 177 76221089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8469010 ↔ P 76221089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 176, value 2. -/
theorem cell2_meet : iter 176 8469010 = iter 176 76221089 := by
  decide +kernel
/-- Cell 3 at j = 1837: u = 11 + 1837*16 = 29403, B = 16936210, arrivals 105/105. -/
theorem cell3_arrivals :
    iter 105 16936210 = 1 ∧ iter 105 152425889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16936210 ↔ P 152425889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 76, value 911. -/
theorem cell3_meet : iter 76 16936210 = iter 76 152425889 := by
  decide +kernel
/-- Cell 4 at j = 1837: u = 19 + 1837*32 = 58803, B = 33870610, arrivals 133/179. -/
theorem cell4_arrivals :
    iter 133 33870610 = 1 ∧ iter 179 304835489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33870610 ↔ P 304835489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 178, value 2. -/
theorem cell4_meet : iter 178 33870610 = iter 178 304835489 := by
  decide +kernel
/-- Cell 5 at j = 1837: u = 3 + 1837*64 = 117571, B = 67720978, arrivals 142/161. -/
theorem cell5_arrivals :
    iter 142 67720978 = 1 ∧ iter 161 609488801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67720978 ↔ P 609488801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 67720978 ≠ iter k 609488801 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1837: u = 99 + 1837*128 = 235235, B = 135495442, arrivals 124/124. -/
theorem cell6_arrivals :
    iter 124 135495442 = 1 ∧ iter 124 1219458977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135495442 ↔ P 1219458977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 16296194. -/
theorem cell6_meet : iter 30 135495442 = iter 30 1219458977 := by
  decide +kernel
/-- Cell 7 at j = 1837: u = 35 + 1837*256 = 470307, B = 270896914, arrivals 182/125. -/
theorem cell7_arrivals :
    iter 182 270896914 = 1 ∧ iter 125 2438072225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270896914 ↔ P 2438072225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 270896914 ≠ iter k 2438072225 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1837: u = 419 + 1837*512 = 940963, B = 541994770, arrivals 137/126. -/
theorem cell8_arrivals :
    iter 137 541994770 = 1 ∧ iter 126 4877952929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541994770 ↔ P 4877952929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 541994770 ≠ iter k 4877952929 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1837: u = 675 + 1837*1024 = 1881763, B = 1083895570, arrivals 138/138. -/
theorem cell9_arrivals :
    iter 138 1083895570 = 1 ∧ iter 138 9755060129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1083895570 ↔ P 9755060129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 62, value 1793. -/
theorem cell9_meet : iter 62 1083895570 = iter 62 9755060129 := by
  decide +kernel
/-- Cell 10 at j = 1837: u = 163 + 1837*2048 = 3762339, B = 2167107346, arrivals 112/128. -/
theorem cell10_arrivals :
    iter 112 2167107346 = 1 ∧ iter 128 19503966113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2167107346 ↔ P 19503966113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 127, value 2. -/
theorem cell10_meet : iter 127 2167107346 = iter 127 19503966113 := by
  decide +kernel
/-- Cell 11 at j = 1837: u = 1187 + 1837*4096 = 7525539, B = 4334710546, arrivals 148/170. -/
theorem cell11_arrivals :
    iter 148 4334710546 = 1 ∧ iter 170 39012394913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4334710546 ↔ P 39012394913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 169, value 2. -/
theorem cell11_meet : iter 169 4334710546 = iter 169 39012394913 := by
  decide +kernel
/-- Cell 12 at j = 1837: u = 7331 + 1837*8192 = 15056035, B = 8672276242, arrivals 114/225. -/
theorem cell12_arrivals :
    iter 114 8672276242 = 1 ∧ iter 225 78050486177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8672276242 ↔ P 78050486177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8672276242 ≠ iter k 78050486177 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1837: u = 3235 + 1837*16384 = 30100643, B = 17337970450, arrivals 188/188. -/
theorem cell13_arrivals :
    iter 188 17337970450 = 1 ∧ iter 188 156041734049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17337970450 ↔ P 156041734049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 111, value 389. -/
theorem cell13_meet : iter 111 17337970450 = iter 111 156041734049 := by
  decide +kernel
/-- Cell 14 at j = 1837: u = 11427 + 1837*32768 = 60206243, B = 34678796050, arrivals 189/208. -/
theorem cell14_arrivals :
    iter 189 34678796050 = 1 ∧ iter 208 312109164449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34678796050 ↔ P 312109164449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 34678796050 ≠ iter k 312109164449 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1837: u = 27811 + 1837*131072 = 240807075, B = 138704875282, arrivals 221/172. -/
theorem cell16_arrivals :
    iter 221 138704875282 = 1 ∧ iter 172 1248343877537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138704875282 ↔ P 1248343877537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 138704875282 ≠ iter k 1248343877537 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1837: u = 224419 + 1837*262144 = 481782947, B = 277506977554, arrivals 203/203. -/
theorem cell17_arrivals :
    iter 203 277506977554 = 1 ∧ iter 203 2497562797985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277506977554 ↔ P 2497562797985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 106, value 596711. -/
theorem cell17_meet : iter 106 277506977554 = iter 106 2497562797985 := by
  decide +kernel
/-- Cell 18 at j = 1837: u = 93347 + 1837*524288 = 963210403, B = 554809192210, arrivals 136/174. -/
theorem cell18_arrivals :
    iter 136 554809192210 = 1 ∧ iter 174 4993282729889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554809192210 ↔ P 4993282729889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 173, value 2. -/
theorem cell18_meet : iter 173 554809192210 = iter 173 4993282729889 := by
  decide +kernel
/-- Cell 28 at j = 1837: u = 409824419 + 1837*452984832 = 832542960803, B = 479544745422610, arrivals 141/182. -/
theorem cell28_arrivals :
    iter 141 479544745422610 = 1 ∧ iter 182 4315902708803489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479544745422610 ↔ P 4315902708803489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 479544745422610 ≠ iter k 4315902708803489 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1837: [5, 7, 8, 12, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 67720978 ≠ iter k 609488801 ∧
    iter k 270896914 ≠ iter k 2438072225 ∧
    iter k 541994770 ≠ iter k 4877952929 ∧
    iter k 8672276242 ≠ iter k 78050486177 ∧
    iter k 34678796050 ≠ iter k 312109164449 ∧
    iter k 138704875282 ≠ iter k 1248343877537 ∧
    iter k 479544745422610 ≠ iter k 4315902708803489 :=
  ⟨cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1837

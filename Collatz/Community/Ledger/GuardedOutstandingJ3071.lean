set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3071.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3071, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3071 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3071.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3071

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










/-- Cell 0 at j = 3071: u = 0 + 3071*2 = 6142, B = 3537874, arrivals 125/114. -/
theorem cell0_arrivals :
    iter 125 3537874 = 1 ∧ iter 114 31840865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3537874 ↔ P 31840865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3537874 ≠ iter k 31840865 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3071: u = 1 + 3071*4 = 12285, B = 7076242, arrivals 145/145. -/
theorem cell1_arrivals :
    iter 145 7076242 = 1 ∧ iter 145 63686177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7076242 ↔ P 63686177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 38, value 9974. -/
theorem cell1_meet : iter 38 7076242 = iter 38 63686177 := by
  decide +kernel
/-- Cell 2 at j = 3071: u = 7 + 3071*8 = 24575, B = 14155282, arrivals 108/116. -/
theorem cell2_arrivals :
    iter 108 14155282 = 1 ∧ iter 116 127397537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14155282 ↔ P 127397537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 115, value 2. -/
theorem cell2_meet : iter 115 14155282 = iter 115 127397537 := by
  decide +kernel
/-- Cell 3 at j = 3071: u = 11 + 3071*16 = 49147, B = 28308754, arrivals 193/193. -/
theorem cell3_arrivals :
    iter 193 28308754 = 1 ∧ iter 193 254778785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28308754 ↔ P 254778785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 61, value 68249. -/
theorem cell3_meet : iter 61 28308754 = iter 61 254778785 := by
  decide +kernel
/-- Cell 4 at j = 3071: u = 19 + 3071*32 = 98291, B = 56615698, arrivals 148/118. -/
theorem cell4_arrivals :
    iter 148 56615698 = 1 ∧ iter 118 509541281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56615698 ↔ P 509541281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 56615698 = iter 147 509541281 := by
  decide +kernel
/-- Cell 5 at j = 3071: u = 3 + 3071*64 = 196547, B = 113211154, arrivals 176/176. -/
theorem cell5_arrivals :
    iter 176 113211154 = 1 ∧ iter 176 1018900385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113211154 ↔ P 1018900385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 55, value 71885. -/
theorem cell5_meet : iter 55 113211154 = iter 55 1018900385 := by
  decide +kernel
/-- Cell 6 at j = 3071: u = 99 + 3071*128 = 393187, B = 226475794, arrivals 123/93. -/
theorem cell6_arrivals :
    iter 123 226475794 = 1 ∧ iter 93 2038282145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226475794 ↔ P 2038282145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 122, value 2. -/
theorem cell6_meet : iter 122 226475794 = iter 122 2038282145 := by
  decide +kernel
/-- Cell 7 at j = 3071: u = 35 + 3071*256 = 786211, B = 452857618, arrivals 159/159. -/
theorem cell7_arrivals :
    iter 159 452857618 = 1 ∧ iter 159 4075718561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452857618 ↔ P 4075718561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 102008018. -/
theorem cell7_meet : iter 18 452857618 = iter 18 4075718561 := by
  decide +kernel
/-- Cell 8 at j = 3071: u = 419 + 3071*512 = 1572771, B = 905916178, arrivals 198/125. -/
theorem cell8_arrivals :
    iter 198 905916178 = 1 ∧ iter 125 8153245601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 905916178 ↔ P 8153245601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 905916178 ≠ iter k 8153245601 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3071: u = 675 + 3071*1024 = 3145379, B = 1811738386, arrivals 153/153. -/
theorem cell9_arrivals :
    iter 153 1811738386 = 1 ∧ iter 153 16305645473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1811738386 ↔ P 16305645473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 131, value 1667. -/
theorem cell9_meet : iter 131 1811738386 = iter 131 16305645473 := by
  decide +kernel
/-- Cell 10 at j = 3071: u = 163 + 3071*2048 = 6289571, B = 3622792978, arrivals 162/154. -/
theorem cell10_arrivals :
    iter 162 3622792978 = 1 ∧ iter 154 32605136801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3622792978 ↔ P 32605136801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 161, value 2. -/
theorem cell10_meet : iter 161 3622792978 = iter 161 32605136801 := by
  decide +kernel
/-- Cell 11 at j = 3071: u = 1187 + 3071*4096 = 12580003, B = 7246081810, arrivals 182/163. -/
theorem cell11_arrivals :
    iter 182 7246081810 = 1 ∧ iter 163 65214736289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7246081810 ↔ P 65214736289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7246081810 ≠ iter k 65214736289 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3071: u = 7331 + 3071*8192 = 25164963, B = 14495018770, arrivals 126/183. -/
theorem cell12_arrivals :
    iter 126 14495018770 = 1 ∧ iter 183 130455168929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14495018770 ↔ P 130455168929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14495018770 ≠ iter k 130455168929 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3071: u = 3235 + 3071*16384 = 50318499, B = 28983455506, arrivals 184/184. -/
theorem cell13_arrivals :
    iter 184 28983455506 = 1 ∧ iter 184 260851099553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28983455506 ↔ P 260851099553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 46, value 348980960. -/
theorem cell13_meet : iter 46 28983455506 = iter 46 260851099553 := by
  decide +kernel
/-- Cell 14 at j = 3071: u = 11427 + 3071*32768 = 100641955, B = 57969766162, arrivals 158/158. -/
theorem cell14_arrivals :
    iter 158 57969766162 = 1 ∧ iter 158 521727895457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57969766162 ↔ P 521727895457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 112, value 52589. -/
theorem cell14_meet : iter 112 57969766162 = iter 112 521727895457 := by
  decide +kernel
/-- Cell 16 at j = 3071: u = 27811 + 3071*131072 = 402549923, B = 231868755730, arrivals 141/160. -/
theorem cell16_arrivals :
    iter 141 231868755730 = 1 ∧ iter 160 2086818801569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231868755730 ↔ P 2086818801569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 231868755730 ≠ iter k 2086818801569 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3071: u = 224419 + 3071*262144 = 805268643, B = 463834738450, arrivals 161/188. -/
theorem cell17_arrivals :
    iter 161 463834738450 = 1 ∧ iter 188 4174512646049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463834738450 ↔ P 4174512646049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 463834738450 ≠ iter k 4174512646049 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3071: u = 93347 + 3071*524288 = 1610181795, B = 927464714002, arrivals 124/162. -/
theorem cell18_arrivals :
    iter 124 927464714002 = 1 ∧ iter 162 8347182426017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 927464714002 ↔ P 8347182426017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 161, value 2. -/
theorem cell18_meet : iter 161 927464714002 = iter 161 8347182426017 := by
  decide +kernel
/-- Cell 28 at j = 3071: u = 409824419 + 3071*452984832 = 1391526243491, B = 801519116250898, arrivals 140/175. -/
theorem cell28_arrivals :
    iter 140 801519116250898 = 1 ∧ iter 175 7213672046258081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 801519116250898 ↔ P 7213672046258081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 801519116250898 ≠ iter k 7213672046258081 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3071: [0, 8, 11, 12, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3537874 ≠ iter k 31840865 ∧
    iter k 905916178 ≠ iter k 8153245601 ∧
    iter k 7246081810 ≠ iter k 65214736289 ∧
    iter k 14495018770 ≠ iter k 130455168929 ∧
    iter k 231868755730 ≠ iter k 2086818801569 ∧
    iter k 463834738450 ≠ iter k 4174512646049 ∧
    iter k 801519116250898 ≠ iter k 7213672046258081 :=
  ⟨cell0_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3071

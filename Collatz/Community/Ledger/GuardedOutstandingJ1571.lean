set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1571.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1571, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1571 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1571.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1571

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










/-- Cell 0 at j = 1571: u = 0 + 1571*2 = 3142, B = 1809874, arrivals 94/151. -/
theorem cell0_arrivals :
    iter 94 1809874 = 1 ∧ iter 151 16288865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1809874 ↔ P 16288865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1809874 ≠ iter k 16288865 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1571: u = 1 + 1571*4 = 6285, B = 3620242, arrivals 95/152. -/
theorem cell1_arrivals :
    iter 95 3620242 = 1 ∧ iter 152 32582177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3620242 ↔ P 32582177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3620242 ≠ iter k 32582177 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1571: u = 7 + 1571*8 = 12575, B = 7243282, arrivals 96/96. -/
theorem cell2_arrivals :
    iter 96 7243282 = 1 ∧ iter 96 65189537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7243282 ↔ P 65189537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 53, value 2045. -/
theorem cell2_meet : iter 53 7243282 = iter 53 65189537 := by
  decide +kernel
/-- Cell 3 at j = 1571: u = 11 + 1571*16 = 25147, B = 14484754, arrivals 116/146. -/
theorem cell3_arrivals :
    iter 116 14484754 = 1 ∧ iter 146 130362785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14484754 ↔ P 130362785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 145, value 2. -/
theorem cell3_meet : iter 145 14484754 = iter 145 130362785 := by
  decide +kernel
/-- Cell 4 at j = 1571: u = 19 + 1571*32 = 50291, B = 28967698, arrivals 136/139. -/
theorem cell4_arrivals :
    iter 136 28967698 = 1 ∧ iter 139 260709281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28967698 ↔ P 260709281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 28967698 ≠ iter k 260709281 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1571: u = 3 + 1571*64 = 100547, B = 57915154, arrivals 156/137. -/
theorem cell5_arrivals :
    iter 156 57915154 = 1 ∧ iter 137 521236385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57915154 ↔ P 521236385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 57915154 ≠ iter k 521236385 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1571: u = 99 + 1571*128 = 201187, B = 115883794, arrivals 119/100. -/
theorem cell6_arrivals :
    iter 119 115883794 = 1 ∧ iter 100 1042954145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115883794 ↔ P 1042954145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 115883794 ≠ iter k 1042954145 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1571: u = 35 + 1571*256 = 402211, B = 231673618, arrivals 185/158. -/
theorem cell7_arrivals :
    iter 185 231673618 = 1 ∧ iter 158 2085062561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231673618 ↔ P 2085062561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 231673618 ≠ iter k 2085062561 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1571: u = 419 + 1571*512 = 804771, B = 463548178, arrivals 121/143. -/
theorem cell8_arrivals :
    iter 121 463548178 = 1 ∧ iter 143 4171933601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463548178 ↔ P 4171933601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 142, value 2. -/
theorem cell8_meet : iter 142 463548178 = iter 142 4171933601 := by
  decide +kernel
/-- Cell 9 at j = 1571: u = 675 + 1571*1024 = 1609379, B = 927002386, arrivals 103/122. -/
theorem cell9_arrivals :
    iter 103 927002386 = 1 ∧ iter 122 8343021473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 927002386 ↔ P 8343021473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 927002386 ≠ iter k 8343021473 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1571: u = 163 + 1571*2048 = 3217571, B = 1853320978, arrivals 142/142. -/
theorem cell10_arrivals :
    iter 142 1853320978 = 1 ∧ iter 142 16679888801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1853320978 ↔ P 16679888801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 57, value 882587. -/
theorem cell10_meet : iter 57 1853320978 = iter 57 16679888801 := by
  decide +kernel
/-- Cell 11 at j = 1571: u = 1187 + 1571*4096 = 6436003, B = 3707137810, arrivals 162/257. -/
theorem cell11_arrivals :
    iter 162 3707137810 = 1 ∧ iter 257 33364240289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3707137810 ↔ P 33364240289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3707137810 ≠ iter k 33364240289 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1571: u = 7331 + 1571*8192 = 12876963, B = 7417130770, arrivals 106/174. -/
theorem cell12_arrivals :
    iter 106 7417130770 = 1 ∧ iter 174 66754176929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7417130770 ↔ P 66754176929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 173, value 2. -/
theorem cell12_meet : iter 173 7417130770 = iter 173 66754176929 := by
  decide +kernel
/-- Cell 13 at j = 1571: u = 3235 + 1571*16384 = 25742499, B = 14827679506, arrivals 191/164. -/
theorem cell13_arrivals :
    iter 191 14827679506 = 1 ∧ iter 164 133449115553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14827679506 ↔ P 133449115553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14827679506 ≠ iter k 133449115553 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1571: u = 11427 + 1571*32768 = 51489955, B = 29658214162, arrivals 165/146. -/
theorem cell14_arrivals :
    iter 165 29658214162 = 1 ∧ iter 146 266923927457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29658214162 ↔ P 266923927457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 29658214162 ≠ iter k 266923927457 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1571: u = 27811 + 1571*131072 = 205941923, B = 118622547730, arrivals 205/205. -/
theorem cell16_arrivals :
    iter 205 118622547730 = 1 ∧ iter 205 1067602929569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118622547730 ↔ P 1067602929569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 352268399. -/
theorem cell16_meet : iter 29 118622547730 = iter 29 1067602929569 := by
  decide +kernel
/-- Cell 17 at j = 1571: u = 224419 + 1571*262144 = 412052643, B = 237342322450, arrivals 130/130. -/
theorem cell17_arrivals :
    iter 130 237342322450 = 1 ∧ iter 130 2136080902049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237342322450 ↔ P 2136080902049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 61, value 784910. -/
theorem cell17_meet : iter 61 237342322450 = iter 61 2136080902049 := by
  decide +kernel
/-- Cell 18 at j = 1571: u = 93347 + 1571*524288 = 823749795, B = 474479882002, arrivals 169/207. -/
theorem cell18_arrivals :
    iter 169 474479882002 = 1 ∧ iter 207 4270318938017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474479882002 ↔ P 4270318938017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 206, value 2. -/
theorem cell18_meet : iter 206 474479882002 = iter 206 4270318938017 := by
  decide +kernel
/-- Cell 28 at j = 1571: u = 409824419 + 1571*452984832 = 712048995491, B = 410140221402898, arrivals 212/193. -/
theorem cell28_arrivals :
    iter 212 410140221402898 = 1 ∧ iter 193 3691261992626081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410140221402898 ↔ P 3691261992626081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 410140221402898 ≠ iter k 3691261992626081 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 1571: [0, 1, 4, 5, 6, 7, 9, 11, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1809874 ≠ iter k 16288865 ∧
    iter k 3620242 ≠ iter k 32582177 ∧
    iter k 28967698 ≠ iter k 260709281 ∧
    iter k 57915154 ≠ iter k 521236385 ∧
    iter k 115883794 ≠ iter k 1042954145 ∧
    iter k 231673618 ≠ iter k 2085062561 ∧
    iter k 927002386 ≠ iter k 8343021473 ∧
    iter k 3707137810 ≠ iter k 33364240289 ∧
    iter k 14827679506 ≠ iter k 133449115553 ∧
    iter k 29658214162 ≠ iter k 266923927457 ∧
    iter k 410140221402898 ≠ iter k 3691261992626081 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1571

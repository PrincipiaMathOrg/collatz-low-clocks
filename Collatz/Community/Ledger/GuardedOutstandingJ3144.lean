set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3144.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3144, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3144 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3144.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3144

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










/-- Cell 0 at j = 3144: u = 0 + 3144*2 = 6288, B = 3621970, arrivals 152/190. -/
theorem cell0_arrivals :
    iter 152 3621970 = 1 ∧ iter 190 32597729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3621970 ↔ P 32597729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 189, value 2. -/
theorem cell0_meet : iter 189 3621970 = iter 189 32597729 := by
  decide +kernel
/-- Cell 1 at j = 3144: u = 1 + 3144*4 = 12577, B = 7244434, arrivals 107/153. -/
theorem cell1_arrivals :
    iter 107 7244434 = 1 ∧ iter 153 65199905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7244434 ↔ P 65199905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 152, value 2. -/
theorem cell1_meet : iter 152 7244434 = iter 152 65199905 := by
  decide +kernel
/-- Cell 2 at j = 3144: u = 7 + 3144*8 = 25159, B = 14491666, arrivals 154/116. -/
theorem cell2_arrivals :
    iter 154 14491666 = 1 ∧ iter 116 130424993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14491666 ↔ P 130424993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 14491666 = iter 153 130424993 := by
  decide +kernel
/-- Cell 3 at j = 3144: u = 11 + 3144*16 = 50315, B = 28981522, arrivals 117/101. -/
theorem cell3_arrivals :
    iter 117 28981522 = 1 ∧ iter 101 260833697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28981522 ↔ P 260833697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 2. -/
theorem cell3_meet : iter 116 28981522 = iter 116 260833697 := by
  decide +kernel
/-- Cell 4 at j = 3144: u = 19 + 3144*32 = 100627, B = 57961234, arrivals 148/175. -/
theorem cell4_arrivals :
    iter 148 57961234 = 1 ∧ iter 175 521651105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57961234 ↔ P 521651105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57961234 ≠ iter k 521651105 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3144: u = 3 + 3144*64 = 201219, B = 115902226, arrivals 138/138. -/
theorem cell5_arrivals :
    iter 138 115902226 = 1 ∧ iter 138 1043120033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115902226 ↔ P 1043120033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 53, value 294374. -/
theorem cell5_meet : iter 53 115902226 = iter 53 1043120033 := by
  decide +kernel
/-- Cell 6 at j = 3144: u = 99 + 3144*128 = 402531, B = 231857938, arrivals 101/139. -/
theorem cell6_arrivals :
    iter 101 231857938 = 1 ∧ iter 139 2086721441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231857938 ↔ P 2086721441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 231857938 = iter 138 2086721441 := by
  decide +kernel
/-- Cell 7 at j = 3144: u = 35 + 3144*256 = 804899, B = 463621906, arrivals 86/86. -/
theorem cell7_arrivals :
    iter 86 463621906 = 1 ∧ iter 86 4172597153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463621906 ↔ P 4172597153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 46414541. -/
theorem cell7_meet : iter 16 463621906 = iter 16 4172597153 := by
  decide +kernel
/-- Cell 8 at j = 3144: u = 419 + 3144*512 = 1610147, B = 927444754, arrivals 160/160. -/
theorem cell8_arrivals :
    iter 160 927444754 = 1 ∧ iter 160 8347002785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 927444754 ↔ P 8347002785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 69636899. -/
theorem cell8_meet : iter 18 927444754 = iter 18 8347002785 := by
  decide +kernel
/-- Cell 9 at j = 3144: u = 675 + 3144*1024 = 3220131, B = 1854795538, arrivals 104/104. -/
theorem cell9_arrivals :
    iter 104 1854795538 = 1 ∧ iter 104 16693159841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1854795538 ↔ P 16693159841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 42, value 163388. -/
theorem cell9_meet : iter 42 1854795538 = iter 42 16693159841 := by
  decide +kernel
/-- Cell 10 at j = 3144: u = 163 + 3144*2048 = 6439075, B = 3708907282, arrivals 143/143. -/
theorem cell10_arrivals :
    iter 143 3708907282 = 1 ∧ iter 143 33380165537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3708907282 ↔ P 33380165537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 110, value 1496. -/
theorem cell10_meet : iter 110 3708907282 = iter 110 33380165537 := by
  decide +kernel
/-- Cell 11 at j = 3144: u = 1187 + 3144*4096 = 12879011, B = 7418310418, arrivals 163/163. -/
theorem cell11_arrivals :
    iter 163 7418310418 = 1 ∧ iter 163 66764793761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7418310418 ↔ P 66764793761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 1548974. -/
theorem cell11_meet : iter 36 7418310418 = iter 36 66764793761 := by
  decide +kernel
/-- Cell 12 at j = 3144: u = 7331 + 3144*8192 = 25762979, B = 14839475986, arrivals 145/221. -/
theorem cell12_arrivals :
    iter 145 14839475986 = 1 ∧ iter 221 133555283873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14839475986 ↔ P 133555283873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 220, value 2. -/
theorem cell12_meet : iter 220 14839475986 = iter 220 133555283873 := by
  decide +kernel
/-- Cell 13 at j = 3144: u = 3235 + 3144*16384 = 51514531, B = 29672369938, arrivals 176/146. -/
theorem cell13_arrivals :
    iter 176 29672369938 = 1 ∧ iter 146 267051329441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29672369938 ↔ P 267051329441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 175, value 2. -/
theorem cell13_meet : iter 175 29672369938 = iter 175 267051329441 := by
  decide +kernel
/-- Cell 14 at j = 3144: u = 11427 + 3144*32768 = 103034019, B = 59347595026, arrivals 109/109. -/
theorem cell14_arrivals :
    iter 109 59347595026 = 1 ∧ iter 109 534128355233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59347595026 ↔ P 534128355233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 29, value 176242061. -/
theorem cell14_meet : iter 29 59347595026 = iter 29 534128355233 := by
  decide +kernel
/-- Cell 16 at j = 3144: u = 27811 + 3144*131072 = 412118179, B = 237380071186, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 237380071186 = 1 ∧ iter 149 2136420640673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237380071186 ↔ P 2136420640673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 116, value 1496. -/
theorem cell16_meet : iter 116 237380071186 = iter 116 2136420640673 := by
  decide +kernel
/-- Cell 17 at j = 3144: u = 224419 + 3144*262144 = 824405155, B = 474857369362, arrivals 226/226. -/
theorem cell17_arrivals :
    iter 226 474857369362 = 1 ∧ iter 226 4273716324257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474857369362 ↔ P 4273716324257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 40, value 167319263. -/
theorem cell17_meet : iter 40 474857369362 = iter 40 4273716324257 := by
  decide +kernel
/-- Cell 18 at j = 3144: u = 93347 + 3144*524288 = 1648454819, B = 949509975826, arrivals 113/162. -/
theorem cell18_arrivals :
    iter 113 949509975826 = 1 ∧ iter 162 8545589782433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 949509975826 ↔ P 8545589782433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 949509975826 ≠ iter k 8545589782433 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3144: u = 409824419 + 3144*452984832 = 1424594136227, B = 820566222466834, arrivals 194/194. -/
theorem cell28_arrivals :
    iter 194 820566222466834 = 1 ∧ iter 194 7385096002201505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 820566222466834 ↔ P 7385096002201505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 257006360630. -/
theorem cell28_meet : iter 37 820566222466834 = iter 37 7385096002201505 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 3144: [4, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 57961234 ≠ iter k 521651105 ∧
    iter k 949509975826 ≠ iter k 8545589782433 :=
  ⟨cell4_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3144

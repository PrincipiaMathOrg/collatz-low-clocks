set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 568.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 568, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 568 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 568.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ568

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










/-- Cell 0 at j = 568: u = 0 + 568*2 = 1136, B = 654418, arrivals 102/67. -/
theorem cell0_arrivals :
    iter 102 654418 = 1 ∧ iter 67 5889761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 654418 ↔ P 5889761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 654418 ≠ iter k 5889761 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 568: u = 1 + 568*4 = 2273, B = 1309330, arrivals 84/84. -/
theorem cell1_arrivals :
    iter 84 1309330 = 1 ∧ iter 84 11783969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1309330 ↔ P 11783969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 19, value 147467. -/
theorem cell1_meet : iter 19 1309330 = iter 19 11783969 := by
  decide +kernel
/-- Cell 2 at j = 568: u = 7 + 568*8 = 4551, B = 2621458, arrivals 123/131. -/
theorem cell2_arrivals :
    iter 123 2621458 = 1 ∧ iter 131 23593121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2621458 ↔ P 23593121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 130, value 2. -/
theorem cell2_meet : iter 130 2621458 = iter 130 23593121 := by
  decide +kernel
/-- Cell 3 at j = 568: u = 11 + 568*16 = 9099, B = 5241106, arrivals 86/162. -/
theorem cell3_arrivals :
    iter 86 5241106 = 1 ∧ iter 162 47169953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5241106 ↔ P 47169953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 161, value 2. -/
theorem cell3_meet : iter 161 5241106 = iter 161 47169953 := by
  decide +kernel
/-- Cell 4 at j = 568: u = 19 + 568*32 = 18195, B = 10480402, arrivals 87/87. -/
theorem cell4_arrivals :
    iter 87 10480402 = 1 ∧ iter 87 94323617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10480402 ↔ P 94323617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 25, value 497972. -/
theorem cell4_meet : iter 25 10480402 = iter 25 94323617 := by
  decide +kernel
/-- Cell 5 at j = 568: u = 3 + 568*64 = 36355, B = 20940562, arrivals 191/191. -/
theorem cell5_arrivals :
    iter 191 20940562 = 1 ∧ iter 191 188465057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20940562 ↔ P 188465057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 85, value 4799. -/
theorem cell5_meet : iter 85 20940562 = iter 85 188465057 := by
  decide +kernel
/-- Cell 6 at j = 568: u = 99 + 568*128 = 72803, B = 41934610, arrivals 211/211. -/
theorem cell6_arrivals :
    iter 211 41934610 = 1 ∧ iter 211 377411489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41934610 ↔ P 377411489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 61, value 101099. -/
theorem cell6_meet : iter 61 41934610 = iter 61 377411489 := by
  decide +kernel
/-- Cell 7 at j = 568: u = 35 + 568*256 = 145443, B = 83775250, arrivals 136/136. -/
theorem cell7_arrivals :
    iter 136 83775250 = 1 ∧ iter 136 753977249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83775250 ↔ P 753977249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 8386985. -/
theorem cell7_meet : iter 16 83775250 = iter 16 753977249 := by
  decide +kernel
/-- Cell 8 at j = 568: u = 419 + 568*512 = 291235, B = 167751442, arrivals 121/121. -/
theorem cell8_arrivals :
    iter 121 167751442 = 1 ∧ iter 121 1509762977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167751442 ↔ P 1509762977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 12595565. -/
theorem cell8_meet : iter 18 167751442 = iter 18 1509762977 := by
  decide +kernel
/-- Cell 9 at j = 568: u = 675 + 568*1024 = 582307, B = 335408914, arrivals 130/111. -/
theorem cell9_arrivals :
    iter 130 335408914 = 1 ∧ iter 111 3018680225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335408914 ↔ P 3018680225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 335408914 ≠ iter k 3018680225 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 568: u = 163 + 568*2048 = 1163427, B = 670134034, arrivals 131/150. -/
theorem cell10_arrivals :
    iter 131 670134034 = 1 ∧ iter 150 6031206305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 670134034 ↔ P 6031206305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 670134034 ≠ iter k 6031206305 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 568: u = 1187 + 568*4096 = 2327715, B = 1340763922, arrivals 94/189. -/
theorem cell11_arrivals :
    iter 94 1340763922 = 1 ∧ iter 189 12066875297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1340763922 ↔ P 12066875297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1340763922 ≠ iter k 12066875297 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 568: u = 7331 + 568*8192 = 4660387, B = 2684382994, arrivals 198/171. -/
theorem cell12_arrivals :
    iter 198 2684382994 = 1 ∧ iter 171 24159446945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2684382994 ↔ P 24159446945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2684382994 ≠ iter k 24159446945 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 568: u = 3235 + 568*16384 = 9309347, B = 5362183954, arrivals 180/194. -/
theorem cell13_arrivals :
    iter 180 5362183954 = 1 ∧ iter 194 48259655585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5362183954 ↔ P 48259655585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 193, value 2. -/
theorem cell13_meet : iter 193 5362183954 = iter 193 48259655585 := by
  decide +kernel
/-- Cell 14 at j = 568: u = 11427 + 568*32768 = 18623651, B = 10727223058, arrivals 97/143. -/
theorem cell14_arrivals :
    iter 97 10727223058 = 1 ∧ iter 143 96545007521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10727223058 ↔ P 96545007521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 142, value 2. -/
theorem cell14_meet : iter 142 10727223058 = iter 142 96545007521 := by
  decide +kernel
/-- Cell 16 at j = 568: u = 27811 + 568*131072 = 74476707, B = 42898583314, arrivals 118/221. -/
theorem cell16_arrivals :
    iter 118 42898583314 = 1 ∧ iter 221 386087249825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42898583314 ↔ P 386087249825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 42898583314 ≠ iter k 386087249825 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 568: u = 224419 + 568*262144 = 149122211, B = 85894393618, arrivals 222/203. -/
theorem cell17_arrivals :
    iter 222 85894393618 = 1 ∧ iter 203 773049542561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85894393618 ↔ P 773049542561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 85894393618 ≠ iter k 773049542561 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 568: u = 93347 + 568*524288 = 297888931, B = 171584024338, arrivals 139/147. -/
theorem cell18_arrivals :
    iter 139 171584024338 = 1 ∧ iter 147 1544256219041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171584024338 ↔ P 1544256219041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 146, value 2. -/
theorem cell18_meet : iter 146 171584024338 = iter 146 1544256219041 := by
  decide +kernel
/-- Cell 28 at j = 568: u = 409824419 + 568*452984832 = 257705208995, B = 148438200381202, arrivals 204/152. -/
theorem cell28_arrivals :
    iter 204 148438200381202 = 1 ∧ iter 152 1335943803430817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148438200381202 ↔ P 1335943803430817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 203, value 2. -/
theorem cell28_meet : iter 203 148438200381202 = iter 203 1335943803430817 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 568: [0, 9, 10, 11, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 654418 ≠ iter k 5889761 ∧
    iter k 335408914 ≠ iter k 3018680225 ∧
    iter k 670134034 ≠ iter k 6031206305 ∧
    iter k 1340763922 ≠ iter k 12066875297 ∧
    iter k 2684382994 ≠ iter k 24159446945 ∧
    iter k 42898583314 ≠ iter k 386087249825 ∧
    iter k 85894393618 ≠ iter k 773049542561 :=
  ⟨cell0_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ568

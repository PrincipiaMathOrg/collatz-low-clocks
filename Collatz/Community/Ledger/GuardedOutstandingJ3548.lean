set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3548.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3548, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3548 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3548.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3548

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










/-- Cell 0 at j = 3548: u = 0 + 3548*2 = 7096, B = 4087378, arrivals 73/187. -/
theorem cell0_arrivals :
    iter 73 4087378 = 1 ∧ iter 187 36786401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4087378 ↔ P 36786401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 186, value 2. -/
theorem cell0_meet : iter 186 4087378 = iter 186 36786401 := by
  decide +kernel
/-- Cell 1 at j = 3548: u = 1 + 3548*4 = 14193, B = 8175250, arrivals 188/104. -/
theorem cell1_arrivals :
    iter 188 8175250 = 1 ∧ iter 104 73577249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8175250 ↔ P 73577249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 187, value 2. -/
theorem cell1_meet : iter 187 8175250 = iter 187 73577249 := by
  decide +kernel
/-- Cell 2 at j = 3548: u = 7 + 3548*8 = 28391, B = 16353298, arrivals 211/113. -/
theorem cell2_arrivals :
    iter 211 16353298 = 1 ∧ iter 113 147179681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16353298 ↔ P 147179681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 210, value 2. -/
theorem cell2_meet : iter 210 16353298 = iter 210 147179681 := by
  decide +kernel
/-- Cell 3 at j = 3548: u = 11 + 3548*16 = 56779, B = 32704786, arrivals 87/128. -/
theorem cell3_arrivals :
    iter 87 32704786 = 1 ∧ iter 128 294343073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32704786 ↔ P 294343073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32704786 ≠ iter k 294343073 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3548: u = 19 + 3548*32 = 113555, B = 65407762, arrivals 88/153. -/
theorem cell4_arrivals :
    iter 88 65407762 = 1 ∧ iter 153 588669857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65407762 ↔ P 588669857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 65407762 ≠ iter k 588669857 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3548: u = 3 + 3548*64 = 227075, B = 130795282, arrivals 154/127. -/
theorem cell5_arrivals :
    iter 154 130795282 = 1 ∧ iter 127 1177157537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130795282 ↔ P 1177157537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 130795282 ≠ iter k 1177157537 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3548: u = 99 + 3548*128 = 454243, B = 261644050, arrivals 117/109. -/
theorem cell6_arrivals :
    iter 117 261644050 = 1 ∧ iter 109 2354796449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261644050 ↔ P 2354796449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 116, value 2. -/
theorem cell6_meet : iter 116 261644050 = iter 116 2354796449 := by
  decide +kernel
/-- Cell 7 at j = 3548: u = 35 + 3548*256 = 908323, B = 523194130, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 523194130 = 1 ∧ iter 156 4708747169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523194130 ↔ P 4708747169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 52378490. -/
theorem cell7_meet : iter 16 523194130 = iter 16 4708747169 := by
  decide +kernel
/-- Cell 8 at j = 3548: u = 419 + 3548*512 = 1816995, B = 1046589202, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 1046589202 = 1 ∧ iter 119 9419302817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1046589202 ↔ P 9419302817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 88, value 371. -/
theorem cell8_meet : iter 88 1046589202 = iter 88 9419302817 := by
  decide +kernel
/-- Cell 9 at j = 3548: u = 675 + 3548*1024 = 3633827, B = 2093084434, arrivals 85/150. -/
theorem cell9_arrivals :
    iter 85 2093084434 = 1 ∧ iter 150 18837759905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2093084434 ↔ P 18837759905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2093084434 ≠ iter k 18837759905 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3548: u = 163 + 3548*2048 = 7266467, B = 4185485074, arrivals 159/197. -/
theorem cell10_arrivals :
    iter 159 4185485074 = 1 ∧ iter 197 37669365665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4185485074 ↔ P 37669365665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 196, value 2. -/
theorem cell10_meet : iter 196 4185485074 = iter 196 37669365665 := by
  decide +kernel
/-- Cell 11 at j = 3548: u = 1187 + 3548*4096 = 14533795, B = 8371466002, arrivals 198/198. -/
theorem cell11_arrivals :
    iter 198 8371466002 = 1 ∧ iter 198 75343194017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8371466002 ↔ P 75343194017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 65, value 3784205. -/
theorem cell11_meet : iter 65 8371466002 = iter 65 75343194017 := by
  decide +kernel
/-- Cell 12 at j = 3548: u = 7331 + 3548*8192 = 29072547, B = 16745787154, arrivals 221/172. -/
theorem cell12_arrivals :
    iter 221 16745787154 = 1 ∧ iter 172 150712084385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16745787154 ↔ P 150712084385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16745787154 ≠ iter k 150712084385 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3548: u = 3235 + 3548*16384 = 58133667, B = 33484992274, arrivals 200/265. -/
theorem cell13_arrivals :
    iter 200 33484992274 = 1 ∧ iter 265 301364930465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33484992274 ↔ P 301364930465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33484992274 ≠ iter k 301364930465 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3548: u = 11427 + 3548*32768 = 116272291, B = 66972839698, arrivals 201/201. -/
theorem cell14_arrivals :
    iter 201 66972839698 = 1 ∧ iter 201 602755557281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66972839698 ↔ P 602755557281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 141, value 182. -/
theorem cell14_meet : iter 141 66972839698 = iter 141 602755557281 := by
  decide +kernel
/-- Cell 16 at j = 3548: u = 27811 + 3548*131072 = 465071267, B = 267881049874, arrivals 211/203. -/
theorem cell16_arrivals :
    iter 211 267881049874 = 1 ∧ iter 203 2410929448865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267881049874 ↔ P 2410929448865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 210, value 2. -/
theorem cell16_meet : iter 210 267881049874 = iter 210 2410929448865 := by
  decide +kernel
/-- Cell 17 at j = 3548: u = 224419 + 3548*262144 = 930311331, B = 535859326738, arrivals 212/147. -/
theorem cell17_arrivals :
    iter 212 535859326738 = 1 ∧ iter 147 4822733940641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535859326738 ↔ P 4822733940641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 535859326738 ≠ iter k 4822733940641 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3548: u = 93347 + 3548*524288 = 1860267171, B = 1071513890578, arrivals 121/251. -/
theorem cell18_arrivals :
    iter 121 1071513890578 = 1 ∧ iter 251 9643625015201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1071513890578 ↔ P 9643625015201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 250, value 2. -/
theorem cell18_meet : iter 250 1071513890578 = iter 250 9643625015201 := by
  decide +kernel
/-- Cell 28 at j = 3548: u = 409824419 + 3548*452984832 = 1607600008355, B = 925977604812562, arrivals 183/164. -/
theorem cell28_arrivals :
    iter 183 925977604812562 = 1 ∧ iter 164 8333798443313057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 925977604812562 ↔ P 8333798443313057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 925977604812562 ≠ iter k 8333798443313057 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3548: [3, 4, 5, 9, 12, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 32704786 ≠ iter k 294343073 ∧
    iter k 65407762 ≠ iter k 588669857 ∧
    iter k 130795282 ≠ iter k 1177157537 ∧
    iter k 2093084434 ≠ iter k 18837759905 ∧
    iter k 16745787154 ≠ iter k 150712084385 ∧
    iter k 33484992274 ≠ iter k 301364930465 ∧
    iter k 535859326738 ≠ iter k 4822733940641 ∧
    iter k 925977604812562 ≠ iter k 8333798443313057 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3548

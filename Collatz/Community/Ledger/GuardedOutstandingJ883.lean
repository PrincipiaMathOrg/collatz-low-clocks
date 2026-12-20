set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 883.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 883, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 883 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 883.  For the 13 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ883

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










/-- Cell 0 at j = 883: u = 0 + 883*2 = 1766, B = 1017298, arrivals 120/147. -/
theorem cell0_arrivals :
    iter 120 1017298 = 1 ∧ iter 147 9155681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1017298 ↔ P 9155681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1017298 ≠ iter k 9155681 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 883: u = 1 + 883*4 = 3533, B = 2035090, arrivals 83/110. -/
theorem cell1_arrivals :
    iter 83 2035090 = 1 ∧ iter 110 18315809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2035090 ↔ P 18315809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2035090 ≠ iter k 18315809 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 883: u = 7 + 883*8 = 7071, B = 4072978, arrivals 92/149. -/
theorem cell2_arrivals :
    iter 92 4072978 = 1 ∧ iter 149 36656801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4072978 ↔ P 36656801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4072978 ≠ iter k 36656801 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 883: u = 11 + 883*16 = 14139, B = 8144146, arrivals 150/150. -/
theorem cell3_arrivals :
    iter 150 8144146 = 1 ∧ iter 150 73297313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8144146 ↔ P 73297313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 84, value 47. -/
theorem cell3_meet : iter 84 8144146 = iter 84 73297313 := by
  decide +kernel
/-- Cell 4 at j = 883: u = 19 + 883*32 = 28275, B = 16286482, arrivals 151/162. -/
theorem cell4_arrivals :
    iter 151 16286482 = 1 ∧ iter 162 146578337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16286482 ↔ P 146578337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 16286482 ≠ iter k 146578337 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 883: u = 3 + 883*64 = 56515, B = 32552722, arrivals 87/255. -/
theorem cell5_arrivals :
    iter 87 32552722 = 1 ∧ iter 255 292974497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32552722 ↔ P 292974497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 254, value 2. -/
theorem cell5_meet : iter 254 32552722 = iter 254 292974497 := by
  decide +kernel
/-- Cell 6 at j = 883: u = 99 + 883*128 = 113123, B = 65158930, arrivals 134/153. -/
theorem cell6_arrivals :
    iter 134 65158930 = 1 ∧ iter 153 586430369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65158930 ↔ P 586430369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 65158930 ≠ iter k 586430369 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 883: u = 35 + 883*256 = 226083, B = 130223890, arrivals 97/97. -/
theorem cell7_arrivals :
    iter 97 130223890 = 1 ∧ iter 97 1172015009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130223890 ↔ P 1172015009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 44000192. -/
theorem cell7_meet : iter 19 130223890 = iter 19 1172015009 := by
  decide +kernel
/-- Cell 8 at j = 883: u = 419 + 883*512 = 452515, B = 260648722, arrivals 98/163. -/
theorem cell8_arrivals :
    iter 98 260648722 = 1 ∧ iter 163 2345838497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260648722 ↔ P 2345838497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 260648722 ≠ iter k 2345838497 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 883: u = 675 + 883*1024 = 904867, B = 521203474, arrivals 156/137. -/
theorem cell9_arrivals :
    iter 156 521203474 = 1 ∧ iter 137 4690831265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521203474 ↔ P 4690831265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 521203474 ≠ iter k 4690831265 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 883: u = 163 + 883*2048 = 1808547, B = 1041723154, arrivals 157/176. -/
theorem cell10_arrivals :
    iter 157 1041723154 = 1 ∧ iter 176 9375508385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1041723154 ↔ P 9375508385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1041723154 ≠ iter k 9375508385 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 883: u = 1187 + 883*4096 = 3617955, B = 2083942162, arrivals 166/166. -/
theorem cell11_arrivals :
    iter 166 2083942162 = 1 ∧ iter 166 18755479457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2083942162 ↔ P 18755479457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 56, value 1984826. -/
theorem cell11_meet : iter 56 2083942162 = iter 56 18755479457 := by
  decide +kernel
/-- Cell 12 at j = 883: u = 7331 + 883*8192 = 7240867, B = 4170739474, arrivals 140/143. -/
theorem cell12_arrivals :
    iter 140 4170739474 = 1 ∧ iter 143 37536655265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4170739474 ↔ P 37536655265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4170739474 ≠ iter k 37536655265 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 883: u = 3235 + 883*16384 = 14470307, B = 8334896914, arrivals 160/141. -/
theorem cell13_arrivals :
    iter 160 8334896914 = 1 ∧ iter 141 75014072225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8334896914 ↔ P 75014072225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8334896914 ≠ iter k 75014072225 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 883: u = 11427 + 883*32768 = 28945571, B = 16672648978, arrivals 180/191. -/
theorem cell14_arrivals :
    iter 180 16672648978 = 1 ∧ iter 191 150053840801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16672648978 ↔ P 150053840801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 16672648978 ≠ iter k 150053840801 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 883: u = 27811 + 883*131072 = 115764387, B = 66680286994, arrivals 144/144. -/
theorem cell16_arrivals :
    iter 144 66680286994 = 1 ∧ iter 144 600122582945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66680286994 ↔ P 600122582945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 445539710. -/
theorem cell16_meet : iter 31 66680286994 = iter 31 600122582945 := by
  decide +kernel
/-- Cell 17 at j = 883: u = 224419 + 883*262144 = 231697571, B = 133457800978, arrivals 164/221. -/
theorem cell17_arrivals :
    iter 164 133457800978 = 1 ∧ iter 221 1201120208801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133457800978 ↔ P 1201120208801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 133457800978 ≠ iter k 1201120208801 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 883: u = 93347 + 883*524288 = 463039651, B = 266710839058, arrivals 108/173. -/
theorem cell18_arrivals :
    iter 108 266710839058 = 1 ∧ iter 173 2400397551521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266710839058 ↔ P 2400397551521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 266710839058 ≠ iter k 2400397551521 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 883: u = 409824419 + 883*452984832 = 400395431075, B = 230627768299282, arrivals 254/254. -/
theorem cell28_arrivals :
    iter 254 230627768299282 = 1 ∧ iter 254 2075649914693537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230627768299282 ↔ P 2075649914693537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 59, value 82371977831. -/
theorem cell28_meet : iter 59 230627768299282 = iter 59 2075649914693537 := by
  decide +kernel
/-- The 13 opposite-parity cells at j = 883: [0, 1, 2, 4, 6, 8, 9, 10, 12, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1017298 ≠ iter k 9155681 ∧
    iter k 2035090 ≠ iter k 18315809 ∧
    iter k 4072978 ≠ iter k 36656801 ∧
    iter k 16286482 ≠ iter k 146578337 ∧
    iter k 65158930 ≠ iter k 586430369 ∧
    iter k 260648722 ≠ iter k 2345838497 ∧
    iter k 521203474 ≠ iter k 4690831265 ∧
    iter k 1041723154 ≠ iter k 9375508385 ∧
    iter k 4170739474 ≠ iter k 37536655265 ∧
    iter k 8334896914 ≠ iter k 75014072225 ∧
    iter k 16672648978 ≠ iter k 150053840801 ∧
    iter k 133457800978 ≠ iter k 1201120208801 ∧
    iter k 266710839058 ≠ iter k 2400397551521 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ883

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 161.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 161, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 161 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 161.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ161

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










/-- Cell 0 at j = 161: u = 0 + 161*2 = 322, B = 185554, arrivals 78/78. -/
theorem cell0_arrivals :
    iter 78 185554 = 1 ∧ iter 78 1669985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185554 ↔ P 1669985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 51, value 629. -/
theorem cell0_meet : iter 51 185554 = iter 51 1669985 := by
  decide +kernel
/-- Cell 1 at j = 161: u = 1 + 161*4 = 645, B = 371602, arrivals 98/60. -/
theorem cell1_arrivals :
    iter 98 371602 = 1 ∧ iter 60 3344417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371602 ↔ P 3344417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 97, value 2. -/
theorem cell1_meet : iter 97 371602 = iter 97 3344417 := by
  decide +kernel
/-- Cell 2 at j = 161: u = 7 + 161*8 = 1295, B = 746002, arrivals 137/118. -/
theorem cell2_arrivals :
    iter 137 746002 = 1 ∧ iter 118 6714017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 746002 ↔ P 6714017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 746002 ≠ iter k 6714017 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 161: u = 11 + 161*16 = 2587, B = 1490194, arrivals 138/138. -/
theorem cell3_arrivals :
    iter 138 1490194 = 1 ∧ iter 138 13411745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1490194 ↔ P 13411745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 56, value 4259. -/
theorem cell3_meet : iter 56 1490194 = iter 56 13411745 := by
  decide +kernel
/-- Cell 4 at j = 161: u = 19 + 161*32 = 5171, B = 2978578, arrivals 82/82. -/
theorem cell4_arrivals :
    iter 82 2978578 = 1 ∧ iter 82 26807201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2978578 ↔ P 26807201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 30, value 119414. -/
theorem cell4_meet : iter 30 2978578 = iter 30 26807201 := by
  decide +kernel
/-- Cell 5 at j = 161: u = 3 + 161*64 = 10307, B = 5936914, arrivals 186/167. -/
theorem cell5_arrivals :
    iter 186 5936914 = 1 ∧ iter 167 53432225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5936914 ↔ P 53432225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 5936914 ≠ iter k 53432225 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 161: u = 99 + 161*128 = 20707, B = 11927314, arrivals 111/149. -/
theorem cell6_arrivals :
    iter 111 11927314 = 1 ∧ iter 149 107345825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11927314 ↔ P 107345825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 148, value 2. -/
theorem cell6_meet : iter 148 11927314 = iter 148 107345825 := by
  decide +kernel
/-- Cell 7 at j = 161: u = 35 + 161*256 = 41251, B = 23760658, arrivals 161/161. -/
theorem cell7_arrivals :
    iter 161 23760658 = 1 ∧ iter 161 213845921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23760658 ↔ P 213845921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 3568124. -/
theorem cell7_meet : iter 17 23760658 = iter 17 213845921 := by
  decide +kernel
/-- Cell 8 at j = 161: u = 419 + 161*512 = 82851, B = 47722258, arrivals 189/189. -/
theorem cell8_arrivals :
    iter 189 47722258 = 1 ∧ iter 189 429500321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47722258 ↔ P 429500321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 6046670. -/
theorem cell8_meet : iter 22 47722258 = iter 22 429500321 := by
  decide +kernel
/-- Cell 9 at j = 161: u = 675 + 161*1024 = 165539, B = 95350546, arrivals 152/90. -/
theorem cell9_arrivals :
    iter 152 95350546 = 1 ∧ iter 90 858154913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95350546 ↔ P 858154913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 151, value 2. -/
theorem cell9_meet : iter 151 95350546 = iter 151 858154913 := by
  decide +kernel
/-- Cell 10 at j = 161: u = 163 + 161*2048 = 329891, B = 190017298, arrivals 88/172. -/
theorem cell10_arrivals :
    iter 88 190017298 = 1 ∧ iter 172 1710155681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190017298 ↔ P 1710155681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 171, value 2. -/
theorem cell10_meet : iter 171 190017298 = iter 171 1710155681 := by
  decide +kernel
/-- Cell 11 at j = 161: u = 1187 + 161*4096 = 660643, B = 380530450, arrivals 173/116. -/
theorem cell11_arrivals :
    iter 173 380530450 = 1 ∧ iter 116 3424774049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380530450 ↔ P 3424774049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 380530450 ≠ iter k 3424774049 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 161: u = 7331 + 161*8192 = 1326243, B = 763916050, arrivals 147/147. -/
theorem cell12_arrivals :
    iter 147 763916050 = 1 ∧ iter 147 6875244449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 763916050 ↔ P 6875244449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 54, value 323372. -/
theorem cell12_meet : iter 54 763916050 = iter 54 6875244449 := by
  decide +kernel
/-- Cell 13 at j = 161: u = 3235 + 161*16384 = 2641059, B = 1521250066, arrivals 129/129. -/
theorem cell13_arrivals :
    iter 129 1521250066 = 1 ∧ iter 129 13691250593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1521250066 ↔ P 13691250593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 87, value 29045. -/
theorem cell13_meet : iter 87 1521250066 = iter 87 13691250593 := by
  decide +kernel
/-- Cell 14 at j = 161: u = 11427 + 161*32768 = 5287075, B = 3045355282, arrivals 195/195. -/
theorem cell14_arrivals :
    iter 195 3045355282 = 1 ∧ iter 195 27408197537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3045355282 ↔ P 27408197537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 94, value 36794. -/
theorem cell14_meet : iter 94 3045355282 = iter 94 27408197537 := by
  decide +kernel
/-- Cell 16 at j = 161: u = 27811 + 161*131072 = 21130403, B = 12171112210, arrivals 159/262. -/
theorem cell16_arrivals :
    iter 159 12171112210 = 1 ∧ iter 262 109540009889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12171112210 ↔ P 109540009889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 12171112210 ≠ iter k 109540009889 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 161: u = 224419 + 161*262144 = 42429603, B = 24439451410, arrivals 122/244. -/
theorem cell17_arrivals :
    iter 122 24439451410 = 1 ∧ iter 244 219955062689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24439451410 ↔ P 219955062689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 243, value 2. -/
theorem cell17_meet : iter 243 24439451410 = iter 243 219955062689 := by
  decide +kernel
/-- Cell 18 at j = 161: u = 93347 + 161*524288 = 84503715, B = 48674139922, arrivals 115/115. -/
theorem cell18_arrivals :
    iter 115 48674139922 = 1 ∧ iter 115 438067259297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48674139922 ↔ P 438067259297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 72, value 19100. -/
theorem cell18_meet : iter 72 48674139922 = iter 72 438067259297 := by
  decide +kernel
/-- Cell 28 at j = 161: u = 409824419 + 161*452984832 = 73340382371, B = 42244060245778, arrivals 180/180. -/
theorem cell28_arrivals :
    iter 180 42244060245778 = 1 ∧ iter 180 380196542212001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42244060245778 ↔ P 380196542212001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 127, value 852545. -/
theorem cell28_meet : iter 127 42244060245778 = iter 127 380196542212001 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 161: [2, 5, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 746002 ≠ iter k 6714017 ∧
    iter k 5936914 ≠ iter k 53432225 ∧
    iter k 380530450 ≠ iter k 3424774049 ∧
    iter k 12171112210 ≠ iter k 109540009889 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ161

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 7.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 7, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 7 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 7.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ7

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



/-- Cell 0 at j = 7: u = 0 + 7*2 = 14, B = 8146, arrivals 64/140. -/
theorem cell0_arrivals :
    iter 64 8146 = 1 ∧ iter 140 73313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8146 ↔ P 73313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 139, value 2. -/
theorem cell0_meet : iter 139 8146 = iter 139 73313 := by
  decide +kernel
/-- Cell 1 at j = 7: u = 1 + 7*4 = 29, B = 16786, arrivals 84/46. -/
theorem cell1_arrivals :
    iter 84 16786 = 1 ∧ iter 46 151073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16786 ↔ P 151073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 83, value 2. -/
theorem cell1_meet : iter 83 16786 = iter 83 151073 := by
  decide +kernel
/-- Cell 2 at j = 7: u = 7 + 7*8 = 63, B = 36370, arrivals 55/55. -/
theorem cell2_arrivals :
    iter 55 36370 = 1 ∧ iter 55 327329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36370 ↔ P 327329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 34, value 821. -/
theorem cell2_meet : iter 34 36370 = iter 34 327329 := by
  decide +kernel
/-- Cell 3 at j = 7: u = 11 + 7*16 = 123, B = 70930, arrivals 56/83. -/
theorem cell3_arrivals :
    iter 56 70930 = 1 ∧ iter 83 638369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70930 ↔ P 638369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 70930 ≠ iter k 638369 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 7: u = 19 + 7*32 = 243, B = 140050, arrivals 133/76. -/
theorem cell4_arrivals :
    iter 133 140050 = 1 ∧ iter 76 1260449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140050 ↔ P 1260449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 140050 ≠ iter k 1260449 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 7: u = 3 + 7*64 = 451, B = 259858, arrivals 118/61. -/
theorem cell5_arrivals :
    iter 118 259858 = 1 ∧ iter 61 2338721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259858 ↔ P 2338721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 259858 ≠ iter k 2338721 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 7: u = 99 + 7*128 = 995, B = 573202, arrivals 143/86. -/
theorem cell6_arrivals :
    iter 143 573202 = 1 ∧ iter 86 5158817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573202 ↔ P 5158817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 573202 ≠ iter k 5158817 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 7: u = 35 + 7*256 = 1827, B = 1052434, arrivals 101/101. -/
theorem cell7_arrivals :
    iter 101 1052434 = 1 ∧ iter 101 9471905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1052434 ↔ P 9471905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 33338. -/
theorem cell7_meet : iter 24 1052434 = iter 24 9471905 := by
  decide +kernel
/-- Cell 8 at j = 7: u = 419 + 7*512 = 4003, B = 2305810, arrivals 145/99. -/
theorem cell8_arrivals :
    iter 145 2305810 = 1 ∧ iter 99 20752289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2305810 ↔ P 20752289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 144, value 2. -/
theorem cell8_meet : iter 144 2305810 = iter 144 20752289 := by
  decide +kernel
/-- Cell 9 at j = 7: u = 675 + 7*1024 = 7843, B = 4517650, arrivals 108/89. -/
theorem cell9_arrivals :
    iter 108 4517650 = 1 ∧ iter 89 40658849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4517650 ↔ P 40658849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 4517650 ≠ iter k 40658849 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 7: u = 163 + 7*2048 = 14499, B = 8351506, arrivals 112/196. -/
theorem cell10_arrivals :
    iter 112 8351506 = 1 ∧ iter 196 75163553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8351506 ↔ P 75163553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 195, value 2. -/
theorem cell10_meet : iter 195 8351506 = iter 195 75163553 := by
  decide +kernel
/-- Cell 11 at j = 7: u = 1187 + 7*4096 = 29859, B = 17198866, arrivals 159/86. -/
theorem cell11_arrivals :
    iter 159 17198866 = 1 ∧ iter 86 154789793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17198866 ↔ P 154789793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 17198866 ≠ iter k 154789793 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 7: u = 7331 + 7*8192 = 64675, B = 37252882, arrivals 76/176. -/
theorem cell12_arrivals :
    iter 76 37252882 = 1 ∧ iter 176 335275937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37252882 ↔ P 335275937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 175, value 2. -/
theorem cell12_meet : iter 175 37252882 = iter 175 335275937 := by
  decide +kernel
/-- Cell 13 at j = 7: u = 3235 + 7*16384 = 117923, B = 67923730, arrivals 142/153. -/
theorem cell13_arrivals :
    iter 142 67923730 = 1 ∧ iter 153 611313569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67923730 ↔ P 611313569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 67923730 ≠ iter k 611313569 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 7: u = 11427 + 7*32768 = 240803, B = 138702610, arrivals 181/246. -/
theorem cell14_arrivals :
    iter 181 138702610 = 1 ∧ iter 246 1248323489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138702610 ↔ P 1248323489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 138702610 ≠ iter k 1248323489 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 7: u = 27811 + 7*131072 = 945315, B = 544501522, arrivals 183/99. -/
theorem cell16_arrivals :
    iter 183 544501522 = 1 ∧ iter 99 4900513697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544501522 ↔ P 4900513697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 182, value 2. -/
theorem cell16_meet : iter 182 544501522 = iter 182 4900513697 := by
  decide +kernel
/-- Cell 17 at j = 7: u = 224419 + 7*262144 = 2059427, B = 1186230034, arrivals 143/116. -/
theorem cell17_arrivals :
    iter 143 1186230034 = 1 ∧ iter 116 10676070305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1186230034 ↔ P 10676070305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 1186230034 ≠ iter k 10676070305 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 7: u = 93347 + 7*524288 = 3763363, B = 2167697170, arrivals 112/128. -/
theorem cell18_arrivals :
    iter 112 2167697170 = 1 ∧ iter 128 19509274529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2167697170 ↔ P 19509274529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 127, value 2. -/
theorem cell18_meet : iter 127 2167697170 = iter 127 19509274529 := by
  decide +kernel
/-- Cell 28 at j = 7: u = 409824419 + 7*452984832 = 3580718243, B = 2062493708050, arrivals 149/217. -/
theorem cell28_arrivals :
    iter 149 2062493708050 = 1 ∧ iter 217 18562443372449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2062493708050 ↔ P 18562443372449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 216, value 2. -/
theorem cell28_meet : iter 216 2062493708050 = iter 216 18562443372449 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 7: [3, 4, 5, 6, 9, 11, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 70930 ≠ iter k 638369 ∧
    iter k 140050 ≠ iter k 1260449 ∧
    iter k 259858 ≠ iter k 2338721 ∧
    iter k 573202 ≠ iter k 5158817 ∧
    iter k 4517650 ≠ iter k 40658849 ∧
    iter k 17198866 ≠ iter k 154789793 ∧
    iter k 67923730 ≠ iter k 611313569 ∧
    iter k 138702610 ≠ iter k 1248323489 ∧
    iter k 1186230034 ≠ iter k 10676070305 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ7

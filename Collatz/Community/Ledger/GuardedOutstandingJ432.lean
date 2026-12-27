set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 432.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 432, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 432 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 432.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ432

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










/-- Cell 0 at j = 432: u = 0 + 432*2 = 864, B = 497746, arrivals 138/100. -/
theorem cell0_arrivals :
    iter 138 497746 = 1 ∧ iter 100 4479713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497746 ↔ P 4479713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 497746 = iter 137 4479713 := by
  decide +kernel
/-- Cell 1 at j = 432: u = 1 + 432*4 = 1729, B = 995986, arrivals 63/109. -/
theorem cell1_arrivals :
    iter 63 995986 = 1 ∧ iter 109 8963873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 995986 ↔ P 8963873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 108, value 2. -/
theorem cell1_meet : iter 108 995986 = iter 108 8963873 := by
  decide +kernel
/-- Cell 2 at j = 432: u = 7 + 432*8 = 3463, B = 1994770, arrivals 56/102. -/
theorem cell2_arrivals :
    iter 56 1994770 = 1 ∧ iter 102 17952929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1994770 ↔ P 17952929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 101, value 2. -/
theorem cell2_meet : iter 101 1994770 = iter 101 17952929 := by
  decide +kernel
/-- Cell 3 at j = 432: u = 11 + 432*16 = 6923, B = 3987730, arrivals 103/206. -/
theorem cell3_arrivals :
    iter 103 3987730 = 1 ∧ iter 206 35889569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3987730 ↔ P 35889569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3987730 ≠ iter k 35889569 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 432: u = 19 + 432*32 = 13843, B = 7973650, arrivals 142/142. -/
theorem cell4_arrivals :
    iter 142 7973650 = 1 ∧ iter 142 71762849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7973650 ↔ P 71762849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 60, value 12818. -/
theorem cell4_meet : iter 60 7973650 = iter 60 71762849 := by
  decide +kernel
/-- Cell 5 at j = 432: u = 3 + 432*64 = 27651, B = 15927058, arrivals 86/151. -/
theorem cell5_arrivals :
    iter 86 15927058 = 1 ∧ iter 151 143343521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15927058 ↔ P 143343521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 15927058 ≠ iter k 143343521 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 432: u = 99 + 432*128 = 55395, B = 31907602, arrivals 87/106. -/
theorem cell6_arrivals :
    iter 87 31907602 = 1 ∧ iter 106 287168417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31907602 ↔ P 287168417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 31907602 ≠ iter k 287168417 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 432: u = 35 + 432*256 = 110627, B = 63721234, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 63721234 = 1 ∧ iter 88 573491105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63721234 ↔ P 573491105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 6379319. -/
theorem cell7_meet : iter 16 63721234 = iter 16 573491105 := by
  decide +kernel
/-- Cell 8 at j = 432: u = 419 + 432*512 = 221603, B = 127643410, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 127643410 = 1 ∧ iter 108 1148790689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127643410 ↔ P 1148790689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 9584066. -/
theorem cell8_meet : iter 18 127643410 = iter 18 1148790689 := by
  decide +kernel
/-- Cell 9 at j = 432: u = 675 + 432*1024 = 443043, B = 255192850, arrivals 193/258. -/
theorem cell9_arrivals :
    iter 193 255192850 = 1 ∧ iter 258 2296735649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255192850 ↔ P 2296735649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 255192850 ≠ iter k 2296735649 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 432: u = 163 + 432*2048 = 884899, B = 509701906, arrivals 72/148. -/
theorem cell10_arrivals :
    iter 72 509701906 = 1 ∧ iter 148 4587317153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509701906 ↔ P 4587317153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 147, value 2. -/
theorem cell10_meet : iter 147 509701906 = iter 147 4587317153 := by
  decide +kernel
/-- Cell 11 at j = 432: u = 1187 + 432*4096 = 1770659, B = 1019899666, arrivals 149/92. -/
theorem cell11_arrivals :
    iter 149 1019899666 = 1 ∧ iter 92 9179096993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1019899666 ↔ P 9179096993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1019899666 ≠ iter k 9179096993 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 432: u = 7331 + 432*8192 = 3546275, B = 2042654482, arrivals 177/280. -/
theorem cell12_arrivals :
    iter 177 2042654482 = 1 ∧ iter 280 18383890337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2042654482 ↔ P 18383890337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2042654482 ≠ iter k 18383890337 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 432: u = 3235 + 432*16384 = 7081123, B = 4078726930, arrivals 124/346. -/
theorem cell13_arrivals :
    iter 124 4078726930 = 1 ∧ iter 346 36708542369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4078726930 ↔ P 36708542369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 345, value 2. -/
theorem cell13_meet : iter 345 4078726930 = iter 345 36708542369 := by
  decide +kernel
/-- Cell 14 at j = 432: u = 11427 + 432*32768 = 14167203, B = 8160309010, arrivals 274/274. -/
theorem cell14_arrivals :
    iter 274 8160309010 = 1 ∧ iter 274 73442781089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8160309010 ↔ P 73442781089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 35, value 92010917. -/
theorem cell14_meet : iter 35 8160309010 = iter 35 73442781089 := by
  decide +kernel
/-- Cell 16 at j = 432: u = 27811 + 432*131072 = 56650915, B = 32630927122, arrivals 181/162. -/
theorem cell16_arrivals :
    iter 181 32630927122 = 1 ∧ iter 162 293678344097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32630927122 ↔ P 293678344097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 32630927122 ≠ iter k 293678344097 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 432: u = 224419 + 432*262144 = 113470627, B = 65359081234, arrivals 201/201. -/
theorem cell17_arrivals :
    iter 201 65359081234 = 1 ∧ iter 201 588231731105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65359081234 ↔ P 588231731105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 47, value 4857833. -/
theorem cell17_meet : iter 47 65359081234 = iter 47 588231731105 := by
  decide +kernel
/-- Cell 18 at j = 432: u = 93347 + 432*524288 = 226585763, B = 130513399570, arrivals 118/164. -/
theorem cell18_arrivals :
    iter 118 130513399570 = 1 ∧ iter 164 1174620596129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130513399570 ↔ P 1174620596129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 163, value 2. -/
theorem cell18_meet : iter 163 130513399570 = iter 163 1174620596129 := by
  decide +kernel
/-- Cell 28 at j = 432: u = 409824419 + 432*452984832 = 196099271843, B = 112953180581650, arrivals 226/226. -/
theorem cell28_arrivals :
    iter 226 112953180581650 = 1 ∧ iter 226 1016578625234849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112953180581650 ↔ P 1016578625234849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 141, value 1253. -/
theorem cell28_meet : iter 141 112953180581650 = iter 141 1016578625234849 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 432: [3, 5, 6, 9, 11, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3987730 ≠ iter k 35889569 ∧
    iter k 15927058 ≠ iter k 143343521 ∧
    iter k 31907602 ≠ iter k 287168417 ∧
    iter k 255192850 ≠ iter k 2296735649 ∧
    iter k 1019899666 ≠ iter k 9179096993 ∧
    iter k 2042654482 ≠ iter k 18383890337 ∧
    iter k 32630927122 ≠ iter k 293678344097 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ432

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2048.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2048, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2048 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2048.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2048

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










/-- Cell 0 at j = 2048: u = 0 + 2048*2 = 4096, B = 2359378, arrivals 164/153. -/
theorem cell0_arrivals :
    iter 164 2359378 = 1 ∧ iter 153 21234401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2359378 ↔ P 21234401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2359378 ≠ iter k 21234401 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2048: u = 1 + 2048*4 = 8193, B = 4719250, arrivals 89/154. -/
theorem cell1_arrivals :
    iter 89 4719250 = 1 ∧ iter 154 42473249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4719250 ↔ P 42473249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4719250 ≠ iter k 42473249 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2048: u = 7 + 2048*8 = 16391, B = 9441298, arrivals 90/109. -/
theorem cell2_arrivals :
    iter 90 9441298 = 1 ∧ iter 109 84971681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9441298 ↔ P 84971681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9441298 ≠ iter k 84971681 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2048: u = 11 + 2048*16 = 32779, B = 18880786, arrivals 91/129. -/
theorem cell3_arrivals :
    iter 91 18880786 = 1 ∧ iter 129 169927073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18880786 ↔ P 169927073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 128, value 2. -/
theorem cell3_meet : iter 128 18880786 = iter 128 169927073 := by
  decide +kernel
/-- Cell 4 at j = 2048: u = 19 + 2048*32 = 65555, B = 37759762, arrivals 92/195. -/
theorem cell4_arrivals :
    iter 92 37759762 = 1 ∧ iter 195 339837857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37759762 ↔ P 339837857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 37759762 ≠ iter k 339837857 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2048: u = 3 + 2048*64 = 131075, B = 75499282, arrivals 112/150. -/
theorem cell5_arrivals :
    iter 112 75499282 = 1 ∧ iter 150 679493537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75499282 ↔ P 679493537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 149, value 2. -/
theorem cell5_meet : iter 149 75499282 = iter 149 679493537 := by
  decide +kernel
/-- Cell 6 at j = 2048: u = 99 + 2048*128 = 262243, B = 151052050, arrivals 121/235. -/
theorem cell6_arrivals :
    iter 121 151052050 = 1 ∧ iter 235 1359468449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151052050 ↔ P 1359468449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 234, value 2. -/
theorem cell6_meet : iter 234 151052050 = iter 234 1359468449 := by
  decide +kernel
/-- Cell 7 at j = 2048: u = 35 + 2048*256 = 524323, B = 302010130, arrivals 190/190. -/
theorem cell7_arrivals :
    iter 190 302010130 = 1 ∧ iter 190 2718091169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302010130 ↔ P 2718091169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 30235115. -/
theorem cell7_meet : iter 16 302010130 = iter 16 2718091169 := by
  decide +kernel
/-- Cell 8 at j = 2048: u = 419 + 2048*512 = 1048995, B = 604221202, arrivals 180/180. -/
theorem cell8_arrivals :
    iter 180 604221202 = 1 ∧ iter 180 5437990817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604221202 ↔ P 5437990817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 45367760. -/
theorem cell8_meet : iter 18 604221202 = iter 18 5437990817 := by
  decide +kernel
/-- Cell 9 at j = 2048: u = 675 + 2048*1024 = 2097827, B = 1208348434, arrivals 200/97. -/
theorem cell9_arrivals :
    iter 200 1208348434 = 1 ∧ iter 97 10875135905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1208348434 ↔ P 10875135905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1208348434 ≠ iter k 10875135905 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2048: u = 163 + 2048*2048 = 4194467, B = 2416013074, arrivals 79/128. -/
theorem cell10_arrivals :
    iter 79 2416013074 = 1 ∧ iter 128 21744117665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2416013074 ↔ P 21744117665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2416013074 ≠ iter k 21744117665 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2048: u = 1187 + 2048*4096 = 8389795, B = 4832522002, arrivals 80/202. -/
theorem cell11_arrivals :
    iter 80 4832522002 = 1 ∧ iter 202 43492698017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4832522002 ↔ P 43492698017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 201, value 2. -/
theorem cell11_meet : iter 201 4832522002 = iter 201 43492698017 := by
  decide +kernel
/-- Cell 12 at j = 2048: u = 7331 + 2048*8192 = 16784547, B = 9667899154, arrivals 100/184. -/
theorem cell12_arrivals :
    iter 100 9667899154 = 1 ∧ iter 184 87011092385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9667899154 ↔ P 87011092385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 183, value 2. -/
theorem cell12_meet : iter 183 9667899154 = iter 183 87011092385 := by
  decide +kernel
/-- Cell 13 at j = 2048: u = 3235 + 2048*16384 = 33557667, B = 19329216274, arrivals 166/128. -/
theorem cell13_arrivals :
    iter 166 19329216274 = 1 ∧ iter 128 173962946465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19329216274 ↔ P 173962946465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 165, value 2. -/
theorem cell13_meet : iter 165 19329216274 = iter 165 173962946465 := by
  decide +kernel
/-- Cell 14 at j = 2048: u = 11427 + 2048*32768 = 67120291, B = 38661287698, arrivals 132/132. -/
theorem cell14_arrivals :
    iter 132 38661287698 = 1 ∧ iter 132 347951589281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38661287698 ↔ P 347951589281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 98, value 87581. -/
theorem cell14_meet : iter 98 38661287698 = iter 98 347951589281 := by
  decide +kernel
/-- Cell 16 at j = 2048: u = 27811 + 2048*131072 = 268463267, B = 154634841874, arrivals 180/180. -/
theorem cell16_arrivals :
    iter 180 154634841874 = 1 ∧ iter 180 1391713576865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154634841874 ↔ P 1391713576865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 46, value 206879003. -/
theorem cell16_meet : iter 46 154634841874 = iter 46 1391713576865 := by
  decide +kernel
/-- Cell 17 at j = 2048: u = 224419 + 2048*262144 = 537095331, B = 309366910738, arrivals 105/189. -/
theorem cell17_arrivals :
    iter 105 309366910738 = 1 ∧ iter 189 2784302196641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309366910738 ↔ P 2784302196641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 188, value 2. -/
theorem cell17_meet : iter 188 309366910738 = iter 188 2784302196641 := by
  decide +kernel
/-- Cell 18 at j = 2048: u = 93347 + 2048*524288 = 1073835171, B = 618529058578, arrivals 171/201. -/
theorem cell18_arrivals :
    iter 171 618529058578 = 1 ∧ iter 201 5566761527201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618529058578 ↔ P 5566761527201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 200, value 2. -/
theorem cell18_meet : iter 200 618529058578 = iter 200 5566761527201 := by
  decide +kernel
/-- Cell 28 at j = 2048: u = 409824419 + 2048*452984832 = 928122760355, B = 534598709964562, arrivals 176/214. -/
theorem cell28_arrivals :
    iter 176 534598709964562 = 1 ∧ iter 214 4811388389681057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534598709964562 ↔ P 4811388389681057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 213, value 2. -/
theorem cell28_meet : iter 213 534598709964562 = iter 213 4811388389681057 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2048: [0, 1, 2, 4, 9, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2359378 ≠ iter k 21234401 ∧
    iter k 4719250 ≠ iter k 42473249 ∧
    iter k 9441298 ≠ iter k 84971681 ∧
    iter k 37759762 ≠ iter k 339837857 ∧
    iter k 1208348434 ≠ iter k 10875135905 ∧
    iter k 2416013074 ≠ iter k 21744117665 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ2048

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1721.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1721, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1721 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1721.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1721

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










/-- Cell 0 at j = 1721: u = 0 + 1721*2 = 3442, B = 1982674, arrivals 83/110. -/
theorem cell0_arrivals :
    iter 83 1982674 = 1 ∧ iter 110 17844065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1982674 ↔ P 17844065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1982674 ≠ iter k 17844065 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1721: u = 1 + 1721*4 = 6885, B = 3965842, arrivals 84/68. -/
theorem cell1_arrivals :
    iter 84 3965842 = 1 ∧ iter 68 35692577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3965842 ↔ P 35692577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 83, value 2. -/
theorem cell1_meet : iter 83 3965842 = iter 83 35692577 := by
  decide +kernel
/-- Cell 2 at j = 1721: u = 7 + 1721*8 = 13775, B = 7934482, arrivals 96/85. -/
theorem cell2_arrivals :
    iter 96 7934482 = 1 ∧ iter 85 71410337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7934482 ↔ P 71410337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7934482 ≠ iter k 71410337 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1721: u = 11 + 1721*16 = 27547, B = 15867154, arrivals 235/143. -/
theorem cell3_arrivals :
    iter 235 15867154 = 1 ∧ iter 143 142804385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15867154 ↔ P 142804385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 234, value 2. -/
theorem cell3_meet : iter 234 15867154 = iter 234 142804385 := by
  decide +kernel
/-- Cell 4 at j = 1721: u = 19 + 1721*32 = 55091, B = 31732498, arrivals 114/114. -/
theorem cell4_arrivals :
    iter 114 31732498 = 1 ∧ iter 114 285592481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31732498 ↔ P 285592481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 56, value 30224. -/
theorem cell4_meet : iter 56 31732498 = iter 56 285592481 := by
  decide +kernel
/-- Cell 5 at j = 1721: u = 3 + 1721*64 = 110147, B = 63444754, arrivals 115/191. -/
theorem cell5_arrivals :
    iter 115 63444754 = 1 ∧ iter 191 571002785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63444754 ↔ P 571002785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 190, value 2. -/
theorem cell5_meet : iter 190 63444754 = iter 190 571002785 := by
  decide +kernel
/-- Cell 6 at j = 1721: u = 99 + 1721*128 = 220387, B = 126942994, arrivals 146/146. -/
theorem cell6_arrivals :
    iter 146 126942994 = 1 ∧ iter 146 1142486945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126942994 ↔ P 1142486945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 14297213. -/
theorem cell6_meet : iter 19 126942994 = iter 19 1142486945 := by
  decide +kernel
/-- Cell 7 at j = 1721: u = 35 + 1721*256 = 440611, B = 253792018, arrivals 147/147. -/
theorem cell7_arrivals :
    iter 147 253792018 = 1 ∧ iter 147 2284128161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253792018 ↔ P 2284128161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 38111789. -/
theorem cell7_meet : iter 17 253792018 = iter 17 2284128161 := by
  decide +kernel
/-- Cell 8 at j = 1721: u = 419 + 1721*512 = 881571, B = 507784978, arrivals 137/137. -/
theorem cell8_arrivals :
    iter 137 507784978 = 1 ∧ iter 137 4570064801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507784978 ↔ P 4570064801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 60, value 272045. -/
theorem cell8_meet : iter 60 507784978 = iter 60 4570064801 := by
  decide +kernel
/-- Cell 9 at j = 1721: u = 675 + 1721*1024 = 1762979, B = 1015475986, arrivals 176/92. -/
theorem cell9_arrivals :
    iter 176 1015475986 = 1 ∧ iter 92 9139283873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1015475986 ↔ P 9139283873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 175, value 2. -/
theorem cell9_meet : iter 175 1015475986 = iter 175 9139283873 := by
  decide +kernel
/-- Cell 10 at j = 1721: u = 163 + 1721*2048 = 3524771, B = 2030268178, arrivals 123/123. -/
theorem cell10_arrivals :
    iter 123 2030268178 = 1 ∧ iter 123 18272413601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2030268178 ↔ P 18272413601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 66, value 50987. -/
theorem cell10_meet : iter 66 2030268178 = iter 66 18272413601 := by
  decide +kernel
/-- Cell 11 at j = 1721: u = 1187 + 1721*4096 = 7050403, B = 4061032210, arrivals 124/124. -/
theorem cell11_arrivals :
    iter 124 4061032210 = 1 ∧ iter 124 36549289889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4061032210 ↔ P 36549289889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 75, value 48404. -/
theorem cell11_meet : iter 75 4061032210 = iter 75 36549289889 := by
  decide +kernel
/-- Cell 12 at j = 1721: u = 7331 + 1721*8192 = 14105763, B = 8124919570, arrivals 95/125. -/
theorem cell12_arrivals :
    iter 95 8124919570 = 1 ∧ iter 125 73124276129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8124919570 ↔ P 73124276129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 124, value 2. -/
theorem cell12_meet : iter 124 8124919570 = iter 124 73124276129 := by
  decide +kernel
/-- Cell 13 at j = 1721: u = 3235 + 1721*16384 = 28200099, B = 16243257106, arrivals 153/183. -/
theorem cell13_arrivals :
    iter 153 16243257106 = 1 ∧ iter 183 146189313953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16243257106 ↔ P 146189313953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 182, value 2. -/
theorem cell13_meet : iter 182 16243257106 = iter 182 146189313953 := by
  decide +kernel
/-- Cell 14 at j = 1721: u = 11427 + 1721*32768 = 56405155, B = 32489369362, arrivals 192/322. -/
theorem cell14_arrivals :
    iter 192 32489369362 = 1 ∧ iter 322 292404324257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32489369362 ↔ P 292404324257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 321, value 2. -/
theorem cell14_meet : iter 321 32489369362 = iter 321 292404324257 := by
  decide +kernel
/-- Cell 16 at j = 1721: u = 27811 + 1721*131072 = 225602723, B = 129947168530, arrivals 240/137. -/
theorem cell16_arrivals :
    iter 240 129947168530 = 1 ∧ iter 137 1169524516769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129947168530 ↔ P 1169524516769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 129947168530 ≠ iter k 1169524516769 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1721: u = 224419 + 1721*262144 = 451374243, B = 259991564050, arrivals 157/203. -/
theorem cell17_arrivals :
    iter 157 259991564050 = 1 ∧ iter 203 2339924076449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259991564050 ↔ P 2339924076449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 202, value 2. -/
theorem cell17_meet : iter 202 259991564050 = iter 202 2339924076449 := by
  decide +kernel
/-- Cell 18 at j = 1721: u = 93347 + 1721*524288 = 902392995, B = 519778365202, arrivals 147/242. -/
theorem cell18_arrivals :
    iter 147 519778365202 = 1 ∧ iter 242 4678005286817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519778365202 ↔ P 4678005286817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 519778365202 ≠ iter k 4678005286817 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1721: u = 409824419 + 1721*452984832 = 779996720291, B = 449278110887698, arrivals 312/217. -/
theorem cell28_arrivals :
    iter 312 449278110887698 = 1 ∧ iter 217 4043502997989281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449278110887698 ↔ P 4043502997989281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 449278110887698 ≠ iter k 4043502997989281 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1721: [0, 2, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1982674 ≠ iter k 17844065 ∧
    iter k 7934482 ≠ iter k 71410337 ∧
    iter k 129947168530 ≠ iter k 1169524516769 ∧
    iter k 519778365202 ≠ iter k 4678005286817 ∧
    iter k 449278110887698 ≠ iter k 4043502997989281 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1721

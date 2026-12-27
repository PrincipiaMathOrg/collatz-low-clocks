set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1340.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1340, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1340 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1340.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1340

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










/-- Cell 0 at j = 1340: u = 0 + 1340*2 = 2680, B = 1543762, arrivals 127/89. -/
theorem cell0_arrivals :
    iter 127 1543762 = 1 ∧ iter 89 13893857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1543762 ↔ P 13893857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 126, value 2. -/
theorem cell0_meet : iter 126 1543762 = iter 126 13893857 := by
  decide +kernel
/-- Cell 1 at j = 1340: u = 1 + 1340*4 = 5361, B = 3088018, arrivals 101/147. -/
theorem cell1_arrivals :
    iter 101 3088018 = 1 ∧ iter 147 27792161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3088018 ↔ P 27792161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 146, value 2. -/
theorem cell1_meet : iter 146 3088018 = iter 146 27792161 := by
  decide +kernel
/-- Cell 2 at j = 1340: u = 7 + 1340*8 = 10727, B = 6178834, arrivals 129/167. -/
theorem cell2_arrivals :
    iter 129 6178834 = 1 ∧ iter 167 55609505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6178834 ↔ P 55609505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 6178834 = iter 166 55609505 := by
  decide +kernel
/-- Cell 3 at j = 1340: u = 11 + 1340*16 = 21451, B = 12355858, arrivals 138/149. -/
theorem cell3_arrivals :
    iter 138 12355858 = 1 ∧ iter 149 111202721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12355858 ↔ P 111202721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12355858 ≠ iter k 111202721 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1340: u = 19 + 1340*32 = 42899, B = 24709906, arrivals 139/150. -/
theorem cell4_arrivals :
    iter 139 24709906 = 1 ∧ iter 150 222389153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24709906 ↔ P 222389153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 24709906 ≠ iter k 222389153 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1340: u = 3 + 1340*64 = 85763, B = 49399570, arrivals 113/97. -/
theorem cell5_arrivals :
    iter 113 49399570 = 1 ∧ iter 97 444596129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49399570 ↔ P 444596129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 112, value 2. -/
theorem cell5_meet : iter 112 49399570 = iter 112 444596129 := by
  decide +kernel
/-- Cell 6 at j = 1340: u = 99 + 1340*128 = 171619, B = 98852626, arrivals 141/141. -/
theorem cell6_arrivals :
    iter 141 98852626 = 1 ∧ iter 141 889673633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98852626 ↔ P 889673633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 4458422. -/
theorem cell6_meet : iter 33 98852626 = iter 33 889673633 := by
  decide +kernel
/-- Cell 7 at j = 1340: u = 35 + 1340*256 = 343075, B = 197611282, arrivals 115/115. -/
theorem cell7_arrivals :
    iter 115 197611282 = 1 ∧ iter 115 1778501537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197611282 ↔ P 1778501537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 19783442. -/
theorem cell7_meet : iter 16 197611282 = iter 16 1778501537 := by
  decide +kernel
/-- Cell 8 at j = 1340: u = 419 + 1340*512 = 686499, B = 395423506, arrivals 219/219. -/
theorem cell8_arrivals :
    iter 219 395423506 = 1 ∧ iter 219 3558811553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395423506 ↔ P 3558811553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 4175192. -/
theorem cell8_meet : iter 24 395423506 = iter 24 3558811553 := by
  decide +kernel
/-- Cell 9 at j = 1340: u = 675 + 1340*1024 = 1372835, B = 790753042, arrivals 147/147. -/
theorem cell9_arrivals :
    iter 147 790753042 = 1 ∧ iter 147 7116777377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 790753042 ↔ P 7116777377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 10567199. -/
theorem cell9_meet : iter 30 790753042 = iter 30 7116777377 := by
  decide +kernel
/-- Cell 10 at j = 1340: u = 163 + 1340*2048 = 2744483, B = 1580822290, arrivals 99/137. -/
theorem cell10_arrivals :
    iter 99 1580822290 = 1 ∧ iter 137 14227400609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1580822290 ↔ P 14227400609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 136, value 2. -/
theorem cell10_meet : iter 136 1580822290 = iter 136 14227400609 := by
  decide +kernel
/-- Cell 11 at j = 1340: u = 1187 + 1340*4096 = 5489827, B = 3162140434, arrivals 157/157. -/
theorem cell11_arrivals :
    iter 157 3162140434 = 1 ∧ iter 157 28459263905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3162140434 ↔ P 28459263905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 25041269. -/
theorem cell11_meet : iter 26 3162140434 = iter 26 28459263905 := by
  decide +kernel
/-- Cell 12 at j = 1340: u = 7331 + 1340*8192 = 10984611, B = 6327136018, arrivals 166/215. -/
theorem cell12_arrivals :
    iter 166 6327136018 = 1 ∧ iter 215 56944224161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6327136018 ↔ P 56944224161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6327136018 ≠ iter k 56944224161 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1340: u = 3235 + 1340*16384 = 21957795, B = 12647690002, arrivals 243/159. -/
theorem cell13_arrivals :
    iter 243 12647690002 = 1 ∧ iter 159 113829210017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12647690002 ↔ P 113829210017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 242, value 2. -/
theorem cell13_meet : iter 242 12647690002 = iter 242 113829210017 := by
  decide +kernel
/-- Cell 14 at j = 1340: u = 11427 + 1340*32768 = 43920547, B = 25298235154, arrivals 244/206. -/
theorem cell14_arrivals :
    iter 244 25298235154 = 1 ∧ iter 206 227684116385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25298235154 ↔ P 227684116385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 243, value 2. -/
theorem cell14_meet : iter 243 25298235154 = iter 243 227684116385 := by
  decide +kernel
/-- Cell 16 at j = 1340: u = 27811 + 1340*131072 = 175664291, B = 101182631698, arrivals 170/105. -/
theorem cell16_arrivals :
    iter 170 101182631698 = 1 ∧ iter 105 910643685281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101182631698 ↔ P 910643685281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 101182631698 ≠ iter k 910643685281 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1340: u = 224419 + 1340*262144 = 351497379, B = 202462490386, arrivals 228/152. -/
theorem cell17_arrivals :
    iter 228 202462490386 = 1 ∧ iter 152 1822162413473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202462490386 ↔ P 1822162413473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 227, value 2. -/
theorem cell17_meet : iter 227 202462490386 = iter 227 1822162413473 := by
  decide +kernel
/-- Cell 18 at j = 1340: u = 93347 + 1340*524288 = 702639267, B = 404720217874, arrivals 191/164. -/
theorem cell18_arrivals :
    iter 191 404720217874 = 1 ∧ iter 164 3642481960865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404720217874 ↔ P 3642481960865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 404720217874 ≠ iter k 3642481960865 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1340: u = 409824419 + 1340*452984832 = 607409499299, B = 349867871596306, arrivals 215/215. -/
theorem cell28_arrivals :
    iter 215 349867871596306 = 1 ∧ iter 215 3148810844366753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349867871596306 ↔ P 3148810844366753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 60, value 6942237311. -/
theorem cell28_meet : iter 60 349867871596306 = iter 60 3148810844366753 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1340: [3, 4, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12355858 ≠ iter k 111202721 ∧
    iter k 24709906 ≠ iter k 222389153 ∧
    iter k 6327136018 ≠ iter k 56944224161 ∧
    iter k 101182631698 ≠ iter k 910643685281 ∧
    iter k 404720217874 ≠ iter k 3642481960865 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1340

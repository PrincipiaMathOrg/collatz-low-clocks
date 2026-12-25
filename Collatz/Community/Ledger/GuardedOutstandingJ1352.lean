set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1352.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1352, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1352 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1352.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1352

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










/-- Cell 0 at j = 1352: u = 0 + 1352*2 = 2704, B = 1557586, arrivals 127/165. -/
theorem cell0_arrivals :
    iter 127 1557586 = 1 ∧ iter 165 14018273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1557586 ↔ P 14018273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 164, value 2. -/
theorem cell0_meet : iter 164 1557586 = iter 164 14018273 := by
  decide +kernel
/-- Cell 1 at j = 1352: u = 1 + 1352*4 = 5409, B = 3115666, arrivals 101/147. -/
theorem cell1_arrivals :
    iter 101 3115666 = 1 ∧ iter 147 28040993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3115666 ↔ P 28040993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 146, value 2. -/
theorem cell1_meet : iter 146 3115666 = iter 146 28040993 := by
  decide +kernel
/-- Cell 2 at j = 1352: u = 7 + 1352*8 = 10823, B = 6234130, arrivals 129/194. -/
theorem cell2_arrivals :
    iter 129 6234130 = 1 ∧ iter 194 56107169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6234130 ↔ P 56107169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6234130 ≠ iter k 56107169 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1352: u = 11 + 1352*16 = 21643, B = 12466450, arrivals 176/138. -/
theorem cell3_arrivals :
    iter 176 12466450 = 1 ∧ iter 138 112198049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12466450 ↔ P 112198049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 175, value 2. -/
theorem cell3_meet : iter 175 12466450 = iter 175 112198049 := by
  decide +kernel
/-- Cell 4 at j = 1352: u = 19 + 1352*32 = 43283, B = 24931090, arrivals 177/123. -/
theorem cell4_arrivals :
    iter 177 24931090 = 1 ∧ iter 123 224379809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24931090 ↔ P 224379809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 24931090 = iter 176 224379809 := by
  decide +kernel
/-- Cell 5 at j = 1352: u = 3 + 1352*64 = 86531, B = 49841938, arrivals 108/170. -/
theorem cell5_arrivals :
    iter 108 49841938 = 1 ∧ iter 170 448577441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49841938 ↔ P 448577441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 49841938 = iter 169 448577441 := by
  decide +kernel
/-- Cell 6 at j = 1352: u = 99 + 1352*128 = 173155, B = 99737362, arrivals 152/152. -/
theorem cell6_arrivals :
    iter 152 99737362 = 1 ∧ iter 152 897636257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99737362 ↔ P 897636257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 1184744. -/
theorem cell6_meet : iter 27 99737362 = iter 27 897636257 := by
  decide +kernel
/-- Cell 7 at j = 1352: u = 35 + 1352*256 = 346147, B = 199380754, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 199380754 = 1 ∧ iter 153 1794426785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199380754 ↔ P 1794426785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 19960589. -/
theorem cell7_meet : iter 16 199380754 = iter 16 1794426785 := by
  decide +kernel
/-- Cell 8 at j = 1352: u = 419 + 1352*512 = 692643, B = 398962450, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 398962450 = 1 ∧ iter 135 3590662049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398962450 ↔ P 3590662049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 29955971. -/
theorem cell8_meet : iter 18 398962450 = iter 18 3590662049 := by
  decide +kernel
/-- Cell 9 at j = 1352: u = 675 + 1352*1024 = 1385123, B = 797830930, arrivals 112/155. -/
theorem cell9_arrivals :
    iter 112 797830930 = 1 ∧ iter 155 7180478369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 797830930 ↔ P 7180478369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 797830930 ≠ iter k 7180478369 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1352: u = 163 + 1352*2048 = 2769059, B = 1594978066, arrivals 183/175. -/
theorem cell10_arrivals :
    iter 183 1594978066 = 1 ∧ iter 175 14354802593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1594978066 ↔ P 14354802593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 182, value 2. -/
theorem cell10_meet : iter 182 1594978066 = iter 182 14354802593 := by
  decide +kernel
/-- Cell 11 at j = 1352: u = 1187 + 1352*4096 = 5538979, B = 3190451986, arrivals 157/130. -/
theorem cell11_arrivals :
    iter 157 3190451986 = 1 ∧ iter 130 28714067873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3190451986 ↔ P 28714067873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3190451986 ≠ iter k 28714067873 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1352: u = 7331 + 1352*8192 = 11082915, B = 6383759122, arrivals 204/147. -/
theorem cell12_arrivals :
    iter 204 6383759122 = 1 ∧ iter 147 57453832097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6383759122 ↔ P 57453832097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6383759122 ≠ iter k 57453832097 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1352: u = 3235 + 1352*16384 = 22154403, B = 12760936210, arrivals 186/151. -/
theorem cell13_arrivals :
    iter 186 12760936210 = 1 ∧ iter 151 114848425889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12760936210 ↔ P 114848425889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12760936210 ≠ iter k 114848425889 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1352: u = 11427 + 1352*32768 = 44313763, B = 25524727570, arrivals 160/160. -/
theorem cell14_arrivals :
    iter 160 25524727570 = 1 ∧ iter 160 229722548129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25524727570 ↔ P 229722548129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 29, value 75799712. -/
theorem cell14_meet : iter 29 25524727570 = iter 29 229722548129 := by
  decide +kernel
/-- Cell 16 at j = 1352: u = 27811 + 1352*131072 = 177237155, B = 102088601362, arrivals 235/192. -/
theorem cell16_arrivals :
    iter 235 102088601362 = 1 ∧ iter 192 918797412257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102088601362 ↔ P 918797412257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 102088601362 ≠ iter k 918797412257 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1352: u = 224419 + 1352*262144 = 354643107, B = 204274429714, arrivals 190/120. -/
theorem cell17_arrivals :
    iter 190 204274429714 = 1 ∧ iter 120 1838469867425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204274429714 ↔ P 1838469867425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 189, value 2. -/
theorem cell17_meet : iter 189 204274429714 = iter 189 1838469867425 := by
  decide +kernel
/-- Cell 18 at j = 1352: u = 93347 + 1352*524288 = 708930723, B = 408344096530, arrivals 137/164. -/
theorem cell18_arrivals :
    iter 137 408344096530 = 1 ∧ iter 164 3675096868769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408344096530 ↔ P 3675096868769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 408344096530 ≠ iter k 3675096868769 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1352: u = 409824419 + 1352*452984832 = 612845317283, B = 352998902755090, arrivals 318/318. -/
theorem cell28_arrivals :
    iter 318 352998902755090 = 1 ∧ iter 318 3176990124795809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352998902755090 ↔ P 3176990124795809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 110561415788. -/
theorem cell28_meet : iter 37 352998902755090 = iter 37 3176990124795809 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1352: [2, 9, 11, 12, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6234130 ≠ iter k 56107169 ∧
    iter k 797830930 ≠ iter k 7180478369 ∧
    iter k 3190451986 ≠ iter k 28714067873 ∧
    iter k 6383759122 ≠ iter k 57453832097 ∧
    iter k 12760936210 ≠ iter k 114848425889 ∧
    iter k 102088601362 ≠ iter k 918797412257 ∧
    iter k 408344096530 ≠ iter k 3675096868769 :=
  ⟨cell2_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1352

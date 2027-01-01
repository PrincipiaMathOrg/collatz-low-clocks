set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3527.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3527, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3527 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3527.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3527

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










/-- Cell 0 at j = 3527: u = 0 + 3527*2 = 7054, B = 4063186, arrivals 60/149. -/
theorem cell0_arrivals :
    iter 60 4063186 = 1 ∧ iter 149 36568673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4063186 ↔ P 36568673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4063186 ≠ iter k 36568673 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3527: u = 1 + 3527*4 = 14109, B = 8126866, arrivals 93/161. -/
theorem cell1_arrivals :
    iter 93 8126866 = 1 ∧ iter 161 73141793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8126866 ↔ P 73141793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 160, value 2. -/
theorem cell1_meet : iter 160 8126866 = iter 160 73141793 := by
  decide +kernel
/-- Cell 2 at j = 3527: u = 7 + 3527*8 = 28223, B = 16256530, arrivals 94/94. -/
theorem cell2_arrivals :
    iter 94 16256530 = 1 ∧ iter 94 146308769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16256530 ↔ P 146308769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 20, value 2746388. -/
theorem cell2_meet : iter 20 16256530 = iter 20 146308769 := by
  decide +kernel
/-- Cell 3 at j = 3527: u = 11 + 3527*16 = 56443, B = 32511250, arrivals 160/160. -/
theorem cell3_arrivals :
    iter 160 32511250 = 1 ∧ iter 160 292601249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32511250 ↔ P 292601249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 40, value 927902. -/
theorem cell3_meet : iter 40 32511250 = iter 40 292601249 := by
  decide +kernel
/-- Cell 4 at j = 3527: u = 19 + 3527*32 = 112883, B = 65020690, arrivals 69/153. -/
theorem cell4_arrivals :
    iter 69 65020690 = 1 ∧ iter 153 585186209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65020690 ↔ P 585186209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 152, value 2. -/
theorem cell4_meet : iter 152 65020690 = iter 152 585186209 := by
  decide +kernel
/-- Cell 5 at j = 3527: u = 3 + 3527*64 = 225731, B = 130021138, arrivals 181/181. -/
theorem cell5_arrivals :
    iter 181 130021138 = 1 ∧ iter 181 1170190241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130021138 ↔ P 1170190241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 16474382. -/
theorem cell5_meet : iter 22 130021138 = iter 22 1170190241 := by
  decide +kernel
/-- Cell 6 at j = 3527: u = 99 + 3527*128 = 451555, B = 260095762, arrivals 193/166. -/
theorem cell6_arrivals :
    iter 193 260095762 = 1 ∧ iter 166 2340861857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260095762 ↔ P 2340861857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 260095762 ≠ iter k 2340861857 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3527: u = 35 + 3527*256 = 902947, B = 520097554, arrivals 137/175. -/
theorem cell7_arrivals :
    iter 137 520097554 = 1 ∧ iter 175 4680877985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520097554 ↔ P 4680877985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 174, value 2. -/
theorem cell7_meet : iter 174 520097554 = iter 174 4680877985 := by
  decide +kernel
/-- Cell 8 at j = 3527: u = 419 + 3527*512 = 1806243, B = 1040396050, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 1040396050 = 1 ∧ iter 100 9363564449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1040396050 ↔ P 9363564449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 29, value 3089621. -/
theorem cell8_meet : iter 29 1040396050 = iter 29 9363564449 := by
  decide +kernel
/-- Cell 9 at j = 3527: u = 675 + 3527*1024 = 3612323, B = 2080698130, arrivals 166/242. -/
theorem cell9_arrivals :
    iter 166 2080698130 = 1 ∧ iter 242 18726283169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2080698130 ↔ P 18726283169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 241, value 2. -/
theorem cell9_meet : iter 241 2080698130 = iter 241 18726283169 := by
  decide +kernel
/-- Cell 10 at j = 3527: u = 163 + 3527*2048 = 7223459, B = 4160712466, arrivals 167/186. -/
theorem cell10_arrivals :
    iter 167 4160712466 = 1 ∧ iter 186 37446412193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4160712466 ↔ P 37446412193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4160712466 ≠ iter k 37446412193 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3527: u = 1187 + 3527*4096 = 14447779, B = 8321920786, arrivals 160/179. -/
theorem cell11_arrivals :
    iter 160 8321920786 = 1 ∧ iter 179 74897287073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8321920786 ↔ P 74897287073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8321920786 ≠ iter k 74897287073 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3527: u = 7331 + 3527*8192 = 28900515, B = 16646696722, arrivals 104/142. -/
theorem cell12_arrivals :
    iter 104 16646696722 = 1 ∧ iter 142 149820270497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16646696722 ↔ P 149820270497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 141, value 2. -/
theorem cell12_meet : iter 141 16646696722 = iter 141 149820270497 := by
  decide +kernel
/-- Cell 13 at j = 3527: u = 3235 + 3527*16384 = 57789603, B = 33286811410, arrivals 162/143. -/
theorem cell13_arrivals :
    iter 162 33286811410 = 1 ∧ iter 143 299581302689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33286811410 ↔ P 299581302689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33286811410 ≠ iter k 299581302689 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3527: u = 11427 + 3527*32768 = 115584163, B = 66576477970, arrivals 158/158. -/
theorem cell14_arrivals :
    iter 158 66576477970 = 1 ∧ iter 158 599188301729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66576477970 ↔ P 599188301729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 42, value 158346092. -/
theorem cell14_meet : iter 42 66576477970 = iter 42 599188301729 := by
  decide +kernel
/-- Cell 16 at j = 3527: u = 27811 + 3527*131072 = 462318755, B = 266295602962, arrivals 249/81. -/
theorem cell16_arrivals :
    iter 249 266295602962 = 1 ∧ iter 81 2396660426657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266295602962 ↔ P 2396660426657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 248, value 2. -/
theorem cell16_meet : iter 248 266295602962 = iter 248 2396660426657 := by
  decide +kernel
/-- Cell 17 at j = 3527: u = 224419 + 3527*262144 = 924806307, B = 532688432914, arrivals 174/212. -/
theorem cell17_arrivals :
    iter 174 532688432914 = 1 ∧ iter 212 4794195896225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532688432914 ↔ P 4794195896225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 211, value 2. -/
theorem cell17_meet : iter 211 532688432914 = iter 211 4794195896225 := by
  decide +kernel
/-- Cell 18 at j = 3527: u = 93347 + 3527*524288 = 1849257123, B = 1065172102930, arrivals 148/175. -/
theorem cell18_arrivals :
    iter 148 1065172102930 = 1 ∧ iter 175 9586548926369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1065172102930 ↔ P 9586548926369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1065172102930 ≠ iter k 9586548926369 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3527: u = 409824419 + 3527*452984832 = 1598087326883, B = 920498300284690, arrivals 199/183. -/
theorem cell28_arrivals :
    iter 199 920498300284690 = 1 ∧ iter 183 8284484702562209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 920498300284690 ↔ P 8284484702562209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 198, value 2. -/
theorem cell28_meet : iter 198 920498300284690 = iter 198 8284484702562209 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3527: [0, 6, 10, 11, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4063186 ≠ iter k 36568673 ∧
    iter k 260095762 ≠ iter k 2340861857 ∧
    iter k 4160712466 ≠ iter k 37446412193 ∧
    iter k 8321920786 ≠ iter k 74897287073 ∧
    iter k 33286811410 ≠ iter k 299581302689 ∧
    iter k 1065172102930 ≠ iter k 9586548926369 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3527

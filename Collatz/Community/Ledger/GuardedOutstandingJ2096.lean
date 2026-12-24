set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2096.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2096, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2096 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2096.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2096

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










/-- Cell 0 at j = 2096: u = 0 + 2096*2 = 4192, B = 2414674, arrivals 80/153. -/
theorem cell0_arrivals :
    iter 80 2414674 = 1 ∧ iter 153 21732065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2414674 ↔ P 21732065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2414674 ≠ iter k 21732065 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2096: u = 1 + 2096*4 = 8385, B = 4829842, arrivals 81/108. -/
theorem cell1_arrivals :
    iter 81 4829842 = 1 ∧ iter 108 43468577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4829842 ↔ P 43468577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4829842 ≠ iter k 43468577 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2096: u = 7 + 2096*8 = 16775, B = 9662482, arrivals 82/155. -/
theorem cell2_arrivals :
    iter 82 9662482 = 1 ∧ iter 155 86962337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9662482 ↔ P 86962337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9662482 ≠ iter k 86962337 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2096: u = 11 + 2096*16 = 33547, B = 19323154, arrivals 156/156. -/
theorem cell3_arrivals :
    iter 156 19323154 = 1 ∧ iter 156 173908385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19323154 ↔ P 173908385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 90, value 47. -/
theorem cell3_meet : iter 90 19323154 = iter 90 173908385 := by
  decide +kernel
/-- Cell 4 at j = 2096: u = 19 + 2096*32 = 67091, B = 38644498, arrivals 138/103. -/
theorem cell4_arrivals :
    iter 138 38644498 = 1 ∧ iter 103 347800481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38644498 ↔ P 347800481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 38644498 ≠ iter k 347800481 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2096: u = 3 + 2096*64 = 134147, B = 77268754, arrivals 101/101. -/
theorem cell5_arrivals :
    iter 101 77268754 = 1 ∧ iter 101 695418785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77268754 ↔ P 695418785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 7342778. -/
theorem cell5_meet : iter 24 77268754 = iter 24 695418785 := by
  decide +kernel
/-- Cell 6 at j = 2096: u = 99 + 2096*128 = 268387, B = 154590994, arrivals 159/132. -/
theorem cell6_arrivals :
    iter 159 154590994 = 1 ∧ iter 132 1391318945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154590994 ↔ P 1391318945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 154590994 ≠ iter k 1391318945 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2096: u = 35 + 2096*256 = 536611, B = 309088018, arrivals 160/160. -/
theorem cell7_arrivals :
    iter 160 309088018 = 1 ∧ iter 160 2781792161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309088018 ↔ P 2781792161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 30943703. -/
theorem cell7_meet : iter 16 309088018 = iter 16 2781792161 := by
  decide +kernel
/-- Cell 8 at j = 2096: u = 419 + 2096*512 = 1073571, B = 618376978, arrivals 169/169. -/
theorem cell8_arrivals :
    iter 169 618376978 = 1 ∧ iter 169 5565392801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618376978 ↔ P 5565392801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 46430642. -/
theorem cell8_meet : iter 18 618376978 = iter 18 5565392801 := by
  decide +kernel
/-- Cell 9 at j = 2096: u = 675 + 2096*1024 = 2146979, B = 1236659986, arrivals 162/246. -/
theorem cell9_arrivals :
    iter 162 1236659986 = 1 ∧ iter 246 11129939873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1236659986 ↔ P 11129939873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 245, value 2. -/
theorem cell9_meet : iter 245 1236659986 = iter 245 11129939873 := by
  decide +kernel
/-- Cell 10 at j = 2096: u = 163 + 2096*2048 = 4292771, B = 2472636178, arrivals 90/144. -/
theorem cell10_arrivals :
    iter 90 2472636178 = 1 ∧ iter 144 22253725601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2472636178 ↔ P 22253725601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 143, value 2. -/
theorem cell10_meet : iter 143 2472636178 = iter 143 22253725601 := by
  decide +kernel
/-- Cell 11 at j = 2096: u = 1187 + 2096*4096 = 8586403, B = 4945768210, arrivals 145/145. -/
theorem cell11_arrivals :
    iter 145 4945768210 = 1 ∧ iter 145 44511913889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4945768210 ↔ P 44511913889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 130, value 38. -/
theorem cell11_meet : iter 130 4945768210 = iter 130 44511913889 := by
  decide +kernel
/-- Cell 12 at j = 2096: u = 7331 + 2096*8192 = 17177763, B = 9894391570, arrivals 165/222. -/
theorem cell12_arrivals :
    iter 165 9894391570 = 1 ∧ iter 222 89049524129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9894391570 ↔ P 89049524129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9894391570 ≠ iter k 89049524129 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2096: u = 3235 + 2096*16384 = 34344099, B = 19782201106, arrivals 147/147. -/
theorem cell13_arrivals :
    iter 147 19782201106 = 1 ∧ iter 147 178039809953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19782201106 ↔ P 178039809953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 114, value 1496. -/
theorem cell13_meet : iter 114 19782201106 = iter 114 178039809953 := by
  decide +kernel
/-- Cell 14 at j = 2096: u = 11427 + 2096*32768 = 68693155, B = 39567257362, arrivals 175/159. -/
theorem cell14_arrivals :
    iter 175 39567257362 = 1 ∧ iter 159 356105316257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39567257362 ↔ P 356105316257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 174, value 2. -/
theorem cell14_meet : iter 174 39567257362 = iter 174 356105316257 := by
  decide +kernel
/-- Cell 16 at j = 2096: u = 27811 + 2096*131072 = 274754723, B = 158258720530, arrivals 234/234. -/
theorem cell16_arrivals :
    iter 234 158258720530 = 1 ∧ iter 234 1424328484769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158258720530 ↔ P 1424328484769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 85, value 1342865. -/
theorem cell16_meet : iter 85 158258720530 = iter 85 1424328484769 := by
  decide +kernel
/-- Cell 17 at j = 2096: u = 224419 + 2096*262144 = 549678243, B = 316614668050, arrivals 86/86. -/
theorem cell17_arrivals :
    iter 86 316614668050 = 1 ∧ iter 86 2849532012449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316614668050 ↔ P 2849532012449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 40, value 37187120. -/
theorem cell17_meet : iter 40 316614668050 = iter 40 2849532012449 := by
  decide +kernel
/-- Cell 18 at j = 2096: u = 93347 + 2096*524288 = 1099000995, B = 633024573202, arrivals 117/152. -/
theorem cell18_arrivals :
    iter 117 633024573202 = 1 ∧ iter 152 5697221158817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 633024573202 ↔ P 5697221158817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 633024573202 ≠ iter k 5697221158817 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2096: u = 409824419 + 2096*452984832 = 949866032291, B = 547122834599698, arrivals 157/268. -/
theorem cell28_arrivals :
    iter 157 547122834599698 = 1 ∧ iter 268 4924105511397281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547122834599698 ↔ P 4924105511397281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 547122834599698 ≠ iter k 4924105511397281 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2096: [0, 1, 2, 4, 6, 12, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2414674 ≠ iter k 21732065 ∧
    iter k 4829842 ≠ iter k 43468577 ∧
    iter k 9662482 ≠ iter k 86962337 ∧
    iter k 38644498 ≠ iter k 347800481 ∧
    iter k 154590994 ≠ iter k 1391318945 ∧
    iter k 9894391570 ≠ iter k 89049524129 ∧
    iter k 633024573202 ≠ iter k 5697221158817 ∧
    iter k 547122834599698 ≠ iter k 4924105511397281 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2096

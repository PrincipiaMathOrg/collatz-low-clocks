set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3892.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3892, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3892 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3892.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3892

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










/-- Cell 0 at j = 3892: u = 0 + 3892*2 = 7784, B = 4483666, arrivals 138/138. -/
theorem cell0_arrivals :
    iter 138 4483666 = 1 ∧ iter 138 40352993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4483666 ↔ P 40352993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 24, value 426080. -/
theorem cell0_meet : iter 24 4483666 = iter 24 40352993 := by
  decide +kernel
/-- Cell 1 at j = 3892: u = 1 + 3892*4 = 15569, B = 8967826, arrivals 93/93. -/
theorem cell1_arrivals :
    iter 93 8967826 = 1 ∧ iter 93 80710433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8967826 ↔ P 80710433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 47, value 668. -/
theorem cell1_meet : iter 47 8967826 = iter 47 80710433 := by
  decide +kernel
/-- Cell 2 at j = 3892: u = 7 + 3892*8 = 31143, B = 17938450, arrivals 224/224. -/
theorem cell2_arrivals :
    iter 224 17938450 = 1 ∧ iter 224 161446049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17938450 ↔ P 161446049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 35, value 5461121. -/
theorem cell2_meet : iter 35 17938450 = iter 35 161446049 := by
  decide +kernel
/-- Cell 3 at j = 3892: u = 11 + 3892*16 = 62283, B = 35875090, arrivals 111/225. -/
theorem cell3_arrivals :
    iter 111 35875090 = 1 ∧ iter 225 322875809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35875090 ↔ P 322875809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 224, value 2. -/
theorem cell3_meet : iter 224 35875090 = iter 224 322875809 := by
  decide +kernel
/-- Cell 4 at j = 3892: u = 19 + 3892*32 = 124563, B = 71748370, arrivals 123/123. -/
theorem cell4_arrivals :
    iter 123 71748370 = 1 ∧ iter 123 645735329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71748370 ↔ P 645735329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 23, value 1515152. -/
theorem cell4_meet : iter 23 71748370 = iter 23 645735329 := by
  decide +kernel
/-- Cell 5 at j = 3892: u = 3 + 3892*64 = 249091, B = 143476498, arrivals 189/97. -/
theorem cell5_arrivals :
    iter 189 143476498 = 1 ∧ iter 97 1291288481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143476498 ↔ P 1291288481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 188, value 2. -/
theorem cell5_meet : iter 188 143476498 = iter 188 1291288481 := by
  decide +kernel
/-- Cell 6 at j = 3892: u = 99 + 3892*128 = 498275, B = 287006482, arrivals 144/228. -/
theorem cell6_arrivals :
    iter 144 287006482 = 1 ∧ iter 228 2583058337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287006482 ↔ P 2583058337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 227, value 2. -/
theorem cell6_meet : iter 227 287006482 = iter 227 2583058337 := by
  decide +kernel
/-- Cell 7 at j = 3892: u = 35 + 3892*256 = 996387, B = 573918994, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 573918994 = 1 ∧ iter 88 5165270945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573918994 ↔ P 5165270945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 57456704. -/
theorem cell7_meet : iter 16 573918994 = iter 16 5165270945 := by
  decide +kernel
/-- Cell 8 at j = 3892: u = 419 + 3892*512 = 1993123, B = 1148038930, arrivals 173/146. -/
theorem cell8_arrivals :
    iter 173 1148038930 = 1 ∧ iter 146 10332350369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1148038930 ↔ P 10332350369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1148038930 ≠ iter k 10332350369 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3892: u = 675 + 3892*1024 = 3986083, B = 2295983890, arrivals 193/120. -/
theorem cell9_arrivals :
    iter 193 2295983890 = 1 ∧ iter 120 20663855009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2295983890 ↔ P 20663855009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2295983890 ≠ iter k 20663855009 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3892: u = 163 + 3892*2048 = 7970979, B = 4591283986, arrivals 148/194. -/
theorem cell10_arrivals :
    iter 148 4591283986 = 1 ∧ iter 194 41321555873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4591283986 ↔ P 41321555873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 193, value 2. -/
theorem cell10_meet : iter 193 4591283986 = iter 193 41321555873 := by
  decide +kernel
/-- Cell 11 at j = 3892: u = 1187 + 3892*4096 = 15942819, B = 9183063826, arrivals 176/176. -/
theorem cell11_arrivals :
    iter 176 9183063826 = 1 ∧ iter 176 82647574433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9183063826 ↔ P 82647574433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 96961988. -/
theorem cell11_meet : iter 24 9183063826 = iter 24 82647574433 := by
  decide +kernel
/-- Cell 12 at j = 3892: u = 7331 + 3892*8192 = 31890595, B = 18368982802, arrivals 150/120. -/
theorem cell12_arrivals :
    iter 150 18368982802 = 1 ∧ iter 120 165320845217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18368982802 ↔ P 165320845217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 149, value 2. -/
theorem cell12_meet : iter 149 18368982802 = iter 149 165320845217 := by
  decide +kernel
/-- Cell 13 at j = 3892: u = 3235 + 3892*16384 = 63769763, B = 36731383570, arrivals 235/235. -/
theorem cell13_arrivals :
    iter 235 36731383570 = 1 ∧ iter 235 330582452129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36731383570 ↔ P 330582452129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 98, value 6739787. -/
theorem cell13_meet : iter 98 36731383570 = iter 98 330582452129 := by
  decide +kernel
/-- Cell 14 at j = 3892: u = 11427 + 3892*32768 = 127544483, B = 73465622290, arrivals 122/217. -/
theorem cell14_arrivals :
    iter 122 73465622290 = 1 ∧ iter 217 661190600609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73465622290 ↔ P 661190600609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 73465622290 ≠ iter k 661190600609 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3892: u = 27811 + 3892*131072 = 510160035, B = 293852180242, arrivals 116/116. -/
theorem cell16_arrivals :
    iter 116 293852180242 = 1 ∧ iter 116 2644669622177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293852180242 ↔ P 2644669622177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 931867544. -/
theorem cell16_meet : iter 40 293852180242 = iter 40 2644669622177 := by
  decide +kernel
/-- Cell 17 at j = 3892: u = 224419 + 3892*262144 = 1020488867, B = 587801587474, arrivals 220/247. -/
theorem cell17_arrivals :
    iter 220 587801587474 = 1 ∧ iter 247 5290214287265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587801587474 ↔ P 5290214287265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 587801587474 ≠ iter k 5290214287265 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3892: u = 93347 + 3892*524288 = 2040622243, B = 1175398412050, arrivals 202/178. -/
theorem cell18_arrivals :
    iter 202 1175398412050 = 1 ∧ iter 178 10578585708449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1175398412050 ↔ P 10578585708449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 1175398412050 = iter 201 10578585708449 := by
  decide +kernel
/-- Cell 28 at j = 3892: u = 409824419 + 3892*452984832 = 1763426790563, B = 1015733831364370, arrivals 283/245. -/
theorem cell28_arrivals :
    iter 283 1015733831364370 = 1 ∧ iter 245 9141604482279329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1015733831364370 ↔ P 9141604482279329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 282, value 2. -/
theorem cell28_meet : iter 282 1015733831364370 = iter 282 9141604482279329 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3892: [8, 9, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1148038930 ≠ iter k 10332350369 ∧
    iter k 2295983890 ≠ iter k 20663855009 ∧
    iter k 73465622290 ≠ iter k 661190600609 ∧
    iter k 587801587474 ≠ iter k 5290214287265 :=
  ⟨cell8_never_meet k, cell9_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3892

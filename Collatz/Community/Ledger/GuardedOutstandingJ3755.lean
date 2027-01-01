set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3755.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3755, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3755 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3755.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3755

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










/-- Cell 0 at j = 3755: u = 0 + 3755*2 = 7510, B = 4325842, arrivals 65/65. -/
theorem cell0_arrivals :
    iter 65 4325842 = 1 ∧ iter 65 38932577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4325842 ↔ P 38932577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 31, value 260138. -/
theorem cell0_meet : iter 31 4325842 = iter 31 38932577 := by
  decide +kernel
/-- Cell 1 at j = 3755: u = 1 + 3755*4 = 15021, B = 8652178, arrivals 120/112. -/
theorem cell1_arrivals :
    iter 120 8652178 = 1 ∧ iter 112 77869601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8652178 ↔ P 77869601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 8652178 = iter 119 77869601 := by
  decide +kernel
/-- Cell 2 at j = 3755: u = 7 + 3755*8 = 30047, B = 17307154, arrivals 86/121. -/
theorem cell2_arrivals :
    iter 86 17307154 = 1 ∧ iter 121 155764385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17307154 ↔ P 155764385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17307154 ≠ iter k 155764385 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3755: u = 11 + 3755*16 = 60091, B = 34612498, arrivals 87/84. -/
theorem cell3_arrivals :
    iter 87 34612498 = 1 ∧ iter 84 311512481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34612498 ↔ P 311512481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34612498 ≠ iter k 311512481 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3755: u = 19 + 3755*32 = 120179, B = 69223186, arrivals 161/161. -/
theorem cell4_arrivals :
    iter 161 69223186 = 1 ∧ iter 161 623008673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69223186 ↔ P 623008673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 50, value 52094. -/
theorem cell4_meet : iter 50 69223186 = iter 50 623008673 := by
  decide +kernel
/-- Cell 5 at j = 3755: u = 3 + 3755*64 = 240323, B = 138426130, arrivals 154/170. -/
theorem cell5_arrivals :
    iter 154 138426130 = 1 ∧ iter 170 1245835169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138426130 ↔ P 1245835169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 138426130 = iter 169 1245835169 := by
  decide +kernel
/-- Cell 6 at j = 3755: u = 99 + 3755*128 = 480739, B = 276905746, arrivals 228/125. -/
theorem cell6_arrivals :
    iter 228 276905746 = 1 ∧ iter 125 2492151713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276905746 ↔ P 2492151713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 276905746 ≠ iter k 2492151713 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3755: u = 35 + 3755*256 = 961315, B = 553717522, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 553717522 = 1 ∧ iter 107 4983457697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553717522 ↔ P 4983457697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 280636022. -/
theorem cell7_meet : iter 20 553717522 = iter 20 4983457697 := by
  decide +kernel
/-- Cell 8 at j = 3755: u = 419 + 3755*512 = 1922979, B = 1107635986, arrivals 141/92. -/
theorem cell8_arrivals :
    iter 141 1107635986 = 1 ∧ iter 92 9968723873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1107635986 ↔ P 9968723873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1107635986 ≠ iter k 9968723873 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3755: u = 675 + 3755*1024 = 3845795, B = 2215178002, arrivals 109/128. -/
theorem cell9_arrivals :
    iter 109 2215178002 = 1 ∧ iter 128 19936602017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2215178002 ↔ P 19936602017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2215178002 ≠ iter k 19936602017 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3755: u = 163 + 3755*2048 = 7690403, B = 4429672210, arrivals 167/240. -/
theorem cell10_arrivals :
    iter 167 4429672210 = 1 ∧ iter 240 39867049889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4429672210 ↔ P 39867049889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4429672210 ≠ iter k 39867049889 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3755: u = 1187 + 3755*4096 = 15381667, B = 8859840274, arrivals 168/168. -/
theorem cell11_arrivals :
    iter 168 8859840274 = 1 ∧ iter 168 79738562465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8859840274 ↔ P 79738562465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 40, value 84289295. -/
theorem cell11_meet : iter 40 8859840274 = iter 40 79738562465 := by
  decide +kernel
/-- Cell 12 at j = 3755: u = 7331 + 3755*8192 = 30768291, B = 17722535698, arrivals 131/242. -/
theorem cell12_arrivals :
    iter 131 17722535698 = 1 ∧ iter 242 159502821281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17722535698 ↔ P 159502821281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17722535698 ≠ iter k 159502821281 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3755: u = 3235 + 3755*16384 = 61525155, B = 35438489362, arrivals 170/197. -/
theorem cell13_arrivals :
    iter 170 35438489362 = 1 ∧ iter 197 318946404257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35438489362 ↔ P 318946404257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35438489362 ≠ iter k 318946404257 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3755: u = 11427 + 3755*32768 = 123055267, B = 70879833874, arrivals 136/190. -/
theorem cell14_arrivals :
    iter 136 70879833874 = 1 ∧ iter 190 637918504865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70879833874 ↔ P 637918504865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 189, value 2. -/
theorem cell14_meet : iter 189 70879833874 = iter 189 637918504865 := by
  decide +kernel
/-- Cell 16 at j = 3755: u = 27811 + 3755*131072 = 492203171, B = 283509026578, arrivals 173/146. -/
theorem cell16_arrivals :
    iter 173 283509026578 = 1 ∧ iter 146 2551581239201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283509026578 ↔ P 2551581239201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 283509026578 ≠ iter k 2551581239201 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3755: u = 224419 + 3755*262144 = 984575139, B = 567115280146, arrivals 239/204. -/
theorem cell17_arrivals :
    iter 239 567115280146 = 1 ∧ iter 204 5104037521313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567115280146 ↔ P 5104037521313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 567115280146 ≠ iter k 5104037521313 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3755: u = 93347 + 3755*524288 = 1968794787, B = 1134025797394, arrivals 240/167. -/
theorem cell18_arrivals :
    iter 240 1134025797394 = 1 ∧ iter 167 10206232176545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1134025797394 ↔ P 10206232176545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1134025797394 ≠ iter k 10206232176545 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3755: u = 409824419 + 3755*452984832 = 1701367868579, B = 979987892301586, arrivals 210/210. -/
theorem cell28_arrivals :
    iter 210 979987892301586 = 1 ∧ iter 210 8819891030714273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 979987892301586 ↔ P 8819891030714273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 72837874316. -/
theorem cell28_meet : iter 47 979987892301586 = iter 47 8819891030714273 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 3755: [2, 3, 6, 8, 9, 10, 12, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17307154 ≠ iter k 155764385 ∧
    iter k 34612498 ≠ iter k 311512481 ∧
    iter k 276905746 ≠ iter k 2492151713 ∧
    iter k 1107635986 ≠ iter k 9968723873 ∧
    iter k 2215178002 ≠ iter k 19936602017 ∧
    iter k 4429672210 ≠ iter k 39867049889 ∧
    iter k 17722535698 ≠ iter k 159502821281 ∧
    iter k 35438489362 ≠ iter k 318946404257 ∧
    iter k 283509026578 ≠ iter k 2551581239201 ∧
    iter k 567115280146 ≠ iter k 5104037521313 ∧
    iter k 1134025797394 ≠ iter k 10206232176545 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3755

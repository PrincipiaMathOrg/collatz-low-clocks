set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3734.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3734, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3734 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3734.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3734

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










/-- Cell 0 at j = 3734: u = 0 + 3734*2 = 7468, B = 4301650, arrivals 57/119. -/
theorem cell0_arrivals :
    iter 57 4301650 = 1 ∧ iter 119 38714849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4301650 ↔ P 38714849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 118, value 2. -/
theorem cell0_meet : iter 118 4301650 = iter 118 38714849 := by
  decide +kernel
/-- Cell 1 at j = 3734: u = 1 + 3734*4 = 14937, B = 8603794, arrivals 131/112. -/
theorem cell1_arrivals :
    iter 131 8603794 = 1 ∧ iter 112 77434145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8603794 ↔ P 77434145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8603794 ≠ iter k 77434145 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3734: u = 7 + 3734*8 = 29879, B = 17210386, arrivals 59/159. -/
theorem cell2_arrivals :
    iter 59 17210386 = 1 ∧ iter 159 154893473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17210386 ↔ P 154893473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 17210386 = iter 158 154893473 := by
  decide +kernel
/-- Cell 3 at j = 3734: u = 11 + 3734*16 = 59755, B = 34418962, arrivals 122/133. -/
theorem cell3_arrivals :
    iter 122 34418962 = 1 ∧ iter 133 309770657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34418962 ↔ P 309770657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34418962 ≠ iter k 309770657 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3734: u = 19 + 3734*32 = 119507, B = 68836114, arrivals 134/134. -/
theorem cell4_arrivals :
    iter 134 68836114 = 1 ∧ iter 134 619525025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68836114 ↔ P 619525025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 56, value 196688. -/
theorem cell4_meet : iter 56 68836114 = iter 56 619525025 := by
  decide +kernel
/-- Cell 5 at j = 3734: u = 3 + 3734*64 = 238979, B = 137651986, arrivals 97/143. -/
theorem cell5_arrivals :
    iter 97 137651986 = 1 ∧ iter 143 1238867873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137651986 ↔ P 1238867873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 142, value 2. -/
theorem cell5_meet : iter 142 137651986 = iter 142 1238867873 := by
  decide +kernel
/-- Cell 6 at j = 3734: u = 99 + 3734*128 = 478051, B = 275357458, arrivals 163/98. -/
theorem cell6_arrivals :
    iter 163 275357458 = 1 ∧ iter 98 2478217121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275357458 ↔ P 2478217121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 275357458 ≠ iter k 2478217121 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3734: u = 35 + 3734*256 = 955939, B = 550620946, arrivals 248/64. -/
theorem cell7_arrivals :
    iter 248 550620946 = 1 ∧ iter 64 4955588513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550620946 ↔ P 4955588513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 247, value 2. -/
theorem cell7_meet : iter 247 550620946 = iter 247 4955588513 := by
  decide +kernel
/-- Cell 8 at j = 3734: u = 419 + 3734*512 = 1912227, B = 1101442834, arrivals 184/203. -/
theorem cell8_arrivals :
    iter 184 1101442834 = 1 ∧ iter 203 9912985505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1101442834 ↔ P 9912985505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1101442834 ≠ iter k 9912985505 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3734: u = 675 + 3734*1024 = 3824291, B = 2202791698, arrivals 101/101. -/
theorem cell9_arrivals :
    iter 101 2202791698 = 1 ∧ iter 101 19825125281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2202791698 ↔ P 19825125281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 41, value 94304513. -/
theorem cell9_meet : iter 41 2202791698 = iter 41 19825125281 := by
  decide +kernel
/-- Cell 10 at j = 3734: u = 163 + 3734*2048 = 7647395, B = 4404899602, arrivals 94/129. -/
theorem cell10_arrivals :
    iter 94 4404899602 = 1 ∧ iter 129 39644096417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4404899602 ↔ P 39644096417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4404899602 ≠ iter k 39644096417 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3734: u = 1187 + 3734*4096 = 15295651, B = 8810295058, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 8810295058 = 1 ∧ iter 130 79292655521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8810295058 ↔ P 79292655521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 52327127. -/
theorem cell11_meet : iter 28 8810295058 = iter 28 79292655521 := by
  decide +kernel
/-- Cell 12 at j = 3734: u = 7331 + 3734*8192 = 30596259, B = 17623445266, arrivals 131/169. -/
theorem cell12_arrivals :
    iter 131 17623445266 = 1 ∧ iter 169 158611007393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17623445266 ↔ P 158611007393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 168, value 2. -/
theorem cell12_meet : iter 168 17623445266 = iter 168 158611007393 := by
  decide +kernel
/-- Cell 13 at j = 3734: u = 3235 + 3734*16384 = 61181091, B = 35240308498, arrivals 132/208. -/
theorem cell13_arrivals :
    iter 132 35240308498 = 1 ∧ iter 208 317162776481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35240308498 ↔ P 317162776481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 207, value 2. -/
theorem cell13_meet : iter 207 35240308498 = iter 207 317162776481 := by
  decide +kernel
/-- Cell 14 at j = 3734: u = 11427 + 3734*32768 = 122367139, B = 70483472146, arrivals 217/231. -/
theorem cell14_arrivals :
    iter 217 70483472146 = 1 ∧ iter 231 634351249313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70483472146 ↔ P 634351249313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 230, value 2. -/
theorem cell14_meet : iter 230 70483472146 = iter 230 634351249313 := by
  decide +kernel
/-- Cell 16 at j = 3734: u = 27811 + 3734*131072 = 489450659, B = 281923579666, arrivals 146/154. -/
theorem cell16_arrivals :
    iter 146 281923579666 = 1 ∧ iter 154 2537312216993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281923579666 ↔ P 2537312216993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 153, value 2. -/
theorem cell16_meet : iter 153 281923579666 = iter 153 2537312216993 := by
  decide +kernel
/-- Cell 17 at j = 3734: u = 224419 + 3734*262144 = 979070115, B = 563944386322, arrivals 193/155. -/
theorem cell17_arrivals :
    iter 193 563944386322 = 1 ∧ iter 155 5075499476897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563944386322 ↔ P 5075499476897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 192, value 2. -/
theorem cell17_meet : iter 192 563944386322 = iter 192 5075499476897 := by
  decide +kernel
/-- Cell 18 at j = 3734: u = 93347 + 3734*524288 = 1957784739, B = 1127684009746, arrivals 110/110. -/
theorem cell18_arrivals :
    iter 110 1127684009746 = 1 ∧ iter 110 10149156087713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1127684009746 ↔ P 10149156087713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 69, value 393329. -/
theorem cell18_meet : iter 69 1127684009746 = iter 69 10149156087713 := by
  decide +kernel
/-- Cell 28 at j = 3734: u = 409824419 + 3734*452984832 = 1691855187107, B = 974508587773714, arrivals 240/240. -/
theorem cell28_arrivals :
    iter 240 974508587773714 = 1 ∧ iter 240 8770577289963425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 974508587773714 ↔ P 8770577289963425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 156, value 4730732. -/
theorem cell28_meet : iter 156 974508587773714 = iter 156 8770577289963425 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3734: [1, 3, 6, 8, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8603794 ≠ iter k 77434145 ∧
    iter k 34418962 ≠ iter k 309770657 ∧
    iter k 275357458 ≠ iter k 2478217121 ∧
    iter k 1101442834 ≠ iter k 9912985505 ∧
    iter k 4404899602 ≠ iter k 39644096417 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ3734

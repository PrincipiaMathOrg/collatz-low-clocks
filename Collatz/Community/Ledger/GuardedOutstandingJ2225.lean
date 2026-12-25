set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2225.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2225, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2225 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2225.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2225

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










/-- Cell 0 at j = 2225: u = 0 + 2225*2 = 4450, B = 2563282, arrivals 88/134. -/
theorem cell0_arrivals :
    iter 88 2563282 = 1 ∧ iter 134 23069537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2563282 ↔ P 23069537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 133, value 2. -/
theorem cell0_meet : iter 133 2563282 = iter 133 23069537 := by
  decide +kernel
/-- Cell 1 at j = 2225: u = 1 + 2225*4 = 8901, B = 5127058, arrivals 124/86. -/
theorem cell1_arrivals :
    iter 124 5127058 = 1 ∧ iter 86 46143521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5127058 ↔ P 46143521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 123, value 2. -/
theorem cell1_meet : iter 123 5127058 = iter 123 46143521 := by
  decide +kernel
/-- Cell 2 at j = 2225: u = 7 + 2225*8 = 17807, B = 10256914, arrivals 106/117. -/
theorem cell2_arrivals :
    iter 106 10256914 = 1 ∧ iter 117 92312225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10256914 ↔ P 92312225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10256914 ≠ iter k 92312225 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2225: u = 11 + 2225*16 = 35611, B = 20512018, arrivals 164/229. -/
theorem cell3_arrivals :
    iter 164 20512018 = 1 ∧ iter 229 184608161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20512018 ↔ P 184608161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20512018 ≠ iter k 184608161 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2225: u = 19 + 2225*32 = 71219, B = 41022226, arrivals 127/92. -/
theorem cell4_arrivals :
    iter 127 41022226 = 1 ∧ iter 92 369200033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41022226 ↔ P 369200033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 41022226 ≠ iter k 369200033 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2225: u = 3 + 2225*64 = 142403, B = 82024210, arrivals 147/147. -/
theorem cell5_arrivals :
    iter 147 82024210 = 1 ∧ iter 147 738217889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82024210 ↔ P 738217889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 118381763. -/
theorem cell5_meet : iter 28 82024210 = iter 28 738217889 := by
  decide +kernel
/-- Cell 6 at j = 2225: u = 99 + 2225*128 = 284899, B = 164101906, arrivals 129/129. -/
theorem cell6_arrivals :
    iter 129 164101906 = 1 ∧ iter 129 1476917153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164101906 ↔ P 1476917153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 87, value 3134. -/
theorem cell6_meet : iter 87 164101906 = iter 87 1476917153 := by
  decide +kernel
/-- Cell 7 at j = 2225: u = 35 + 2225*256 = 569635, B = 328109842, arrivals 149/149. -/
theorem cell7_arrivals :
    iter 149 328109842 = 1 ∧ iter 149 2952988577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328109842 ↔ P 2952988577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 49272050. -/
theorem cell7_meet : iter 17 328109842 = iter 17 2952988577 := by
  decide +kernel
/-- Cell 8 at j = 2225: u = 419 + 2225*512 = 1139619, B = 656420626, arrivals 131/131. -/
theorem cell8_arrivals :
    iter 131 656420626 = 1 ∧ iter 131 5907785633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 656420626 ↔ P 5907785633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 55448030. -/
theorem cell8_meet : iter 21 656420626 = iter 21 5907785633 := by
  decide +kernel
/-- Cell 9 at j = 2225: u = 675 + 2225*1024 = 2279075, B = 1312747282, arrivals 132/132. -/
theorem cell9_arrivals :
    iter 132 1312747282 = 1 ∧ iter 132 11814725537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1312747282 ↔ P 11814725537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 55444061. -/
theorem cell9_meet : iter 22 1312747282 = iter 22 11814725537 := by
  decide +kernel
/-- Cell 10 at j = 2225: u = 163 + 2225*2048 = 4556963, B = 2624810770, arrivals 163/198. -/
theorem cell10_arrivals :
    iter 163 2624810770 = 1 ∧ iter 198 23623296929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2624810770 ↔ P 23623296929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2624810770 ≠ iter k 23623296929 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2225: u = 1187 + 2225*4096 = 9114787, B = 5250117394, arrivals 172/237. -/
theorem cell11_arrivals :
    iter 172 5250117394 = 1 ∧ iter 237 47251056545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5250117394 ↔ P 47251056545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5250117394 ≠ iter k 47251056545 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2225: u = 7331 + 2225*8192 = 18234531, B = 10503089938, arrivals 116/181. -/
theorem cell12_arrivals :
    iter 116 10503089938 = 1 ∧ iter 181 94527809441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10503089938 ↔ P 94527809441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10503089938 ≠ iter k 94527809441 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2225: u = 3235 + 2225*16384 = 36457635, B = 20999597842, arrivals 117/101. -/
theorem cell13_arrivals :
    iter 117 20999597842 = 1 ∧ iter 101 188996380577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20999597842 ↔ P 188996380577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 116, value 2. -/
theorem cell13_meet : iter 116 20999597842 = iter 116 188996380577 := by
  decide +kernel
/-- Cell 14 at j = 2225: u = 11427 + 2225*32768 = 72920227, B = 42002050834, arrivals 240/148. -/
theorem cell14_arrivals :
    iter 240 42002050834 = 1 ∧ iter 148 378018457505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42002050834 ↔ P 378018457505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 239, value 2. -/
theorem cell14_meet : iter 239 42002050834 = iter 239 378018457505 := by
  decide +kernel
/-- Cell 16 at j = 2225: u = 27811 + 2225*131072 = 291663011, B = 167997894418, arrivals 139/242. -/
theorem cell16_arrivals :
    iter 139 167997894418 = 1 ∧ iter 242 1511981049761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167997894418 ↔ P 1511981049761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 167997894418 ≠ iter k 1511981049761 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2225: u = 224419 + 2225*262144 = 583494819, B = 336093015826, arrivals 86/178. -/
theorem cell17_arrivals :
    iter 86 336093015826 = 1 ∧ iter 178 3024837142433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336093015826 ↔ P 3024837142433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 177, value 2. -/
theorem cell17_meet : iter 177 336093015826 = iter 177 3024837142433 := by
  decide +kernel
/-- Cell 18 at j = 2225: u = 93347 + 2225*524288 = 1166634147, B = 671981268754, arrivals 155/187. -/
theorem cell18_arrivals :
    iter 155 671981268754 = 1 ∧ iter 187 6047831418785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 671981268754 ↔ P 6047831418785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 186, value 2. -/
theorem cell18_meet : iter 186 671981268754 = iter 186 6047831418785 := by
  decide +kernel
/-- Cell 28 at j = 2225: u = 409824419 + 2225*452984832 = 1008301075619, B = 580781419556626, arrivals 249/176. -/
theorem cell28_arrivals :
    iter 249 580781419556626 = 1 ∧ iter 176 5227032776009633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580781419556626 ↔ P 5227032776009633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 580781419556626 ≠ iter k 5227032776009633 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2225: [2, 3, 4, 10, 11, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10256914 ≠ iter k 92312225 ∧
    iter k 20512018 ≠ iter k 184608161 ∧
    iter k 41022226 ≠ iter k 369200033 ∧
    iter k 2624810770 ≠ iter k 23623296929 ∧
    iter k 5250117394 ≠ iter k 47251056545 ∧
    iter k 10503089938 ≠ iter k 94527809441 ∧
    iter k 167997894418 ≠ iter k 1511981049761 ∧
    iter k 580781419556626 ≠ iter k 5227032776009633 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2225

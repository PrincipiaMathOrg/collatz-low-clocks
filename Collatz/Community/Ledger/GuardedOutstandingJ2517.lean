set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2517.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2517, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2517 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2517.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2517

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










/-- Cell 0 at j = 2517: u = 0 + 2517*2 = 5034, B = 2899666, arrivals 139/139. -/
theorem cell0_arrivals :
    iter 139 2899666 = 1 ∧ iter 139 26096993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2899666 ↔ P 26096993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 33, value 130781. -/
theorem cell0_meet : iter 33 2899666 = iter 33 26096993 := by
  decide +kernel
/-- Cell 1 at j = 2517: u = 1 + 2517*4 = 10069, B = 5799826, arrivals 132/124. -/
theorem cell1_arrivals :
    iter 132 5799826 = 1 ∧ iter 124 52198433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5799826 ↔ P 52198433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 131, value 2. -/
theorem cell1_meet : iter 131 5799826 = iter 131 52198433 := by
  decide +kernel
/-- Cell 2 at j = 2517: u = 7 + 2517*8 = 20143, B = 11602450, arrivals 141/149. -/
theorem cell2_arrivals :
    iter 141 11602450 = 1 ∧ iter 149 104422049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11602450 ↔ P 104422049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 148, value 2. -/
theorem cell2_meet : iter 148 11602450 = iter 148 104422049 := by
  decide +kernel
/-- Cell 3 at j = 2517: u = 11 + 2517*16 = 40283, B = 23203090, arrivals 180/85. -/
theorem cell3_arrivals :
    iter 180 23203090 = 1 ∧ iter 85 208827809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23203090 ↔ P 208827809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23203090 ≠ iter k 208827809 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2517: u = 19 + 2517*32 = 80563, B = 46404370, arrivals 86/105. -/
theorem cell4_arrivals :
    iter 86 46404370 = 1 ∧ iter 105 417639329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46404370 ↔ P 417639329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 46404370 ≠ iter k 417639329 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2517: u = 3 + 2517*64 = 161091, B = 92788498, arrivals 201/144. -/
theorem cell5_arrivals :
    iter 201 92788498 = 1 ∧ iter 144 835096481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92788498 ↔ P 835096481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 92788498 ≠ iter k 835096481 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2517: u = 99 + 2517*128 = 322275, B = 185630482, arrivals 202/145. -/
theorem cell6_arrivals :
    iter 202 185630482 = 1 ∧ iter 145 1670674337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185630482 ↔ P 1670674337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 185630482 ≠ iter k 1670674337 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2517: u = 35 + 2517*256 = 644387, B = 371166994, arrivals 146/238. -/
theorem cell7_arrivals :
    iter 146 371166994 = 1 ∧ iter 238 3340502945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371166994 ↔ P 3340502945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 237, value 2. -/
theorem cell7_meet : iter 237 371166994 = iter 237 3340502945 := by
  decide +kernel
/-- Cell 8 at j = 2517: u = 419 + 2517*512 = 1289123, B = 742534930, arrivals 147/147. -/
theorem cell8_arrivals :
    iter 147 742534930 = 1 ∧ iter 147 6682814369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 742534930 ↔ P 6682814369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 63, value 5528. -/
theorem cell8_meet : iter 63 742534930 = iter 63 6682814369 := by
  decide +kernel
/-- Cell 9 at j = 2517: u = 675 + 2517*1024 = 2578083, B = 1484975890, arrivals 129/129. -/
theorem cell9_arrivals :
    iter 129 1484975890 = 1 ∧ iter 129 13364783009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1484975890 ↔ P 13364783009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 31359080. -/
theorem cell9_meet : iter 23 1484975890 = iter 23 13364783009 := by
  decide +kernel
/-- Cell 10 at j = 2517: u = 163 + 2517*2048 = 5154979, B = 2969267986, arrivals 187/130. -/
theorem cell10_arrivals :
    iter 187 2969267986 = 1 ∧ iter 130 26723411873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2969267986 ↔ P 26723411873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2969267986 ≠ iter k 26723411873 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2517: u = 1187 + 2517*4096 = 10310819, B = 5939031826, arrivals 142/169. -/
theorem cell11_arrivals :
    iter 142 5939031826 = 1 ∧ iter 169 53451286433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5939031826 ↔ P 53451286433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5939031826 ≠ iter k 53451286433 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2517: u = 7331 + 2517*8192 = 20626595, B = 11880918802, arrivals 151/216. -/
theorem cell12_arrivals :
    iter 151 11880918802 = 1 ∧ iter 216 106928269217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11880918802 ↔ P 106928269217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11880918802 ≠ iter k 106928269217 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2517: u = 3235 + 2517*16384 = 41241763, B = 23755255570, arrivals 133/190. -/
theorem cell13_arrivals :
    iter 133 23755255570 = 1 ∧ iter 190 213797300129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23755255570 ↔ P 213797300129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23755255570 ≠ iter k 213797300129 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2517: u = 11427 + 2517*32768 = 82488483, B = 47513366290, arrivals 134/218. -/
theorem cell14_arrivals :
    iter 134 47513366290 = 1 ∧ iter 218 427620296609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47513366290 ↔ P 427620296609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 217, value 2. -/
theorem cell14_meet : iter 217 47513366290 = iter 217 427620296609 := by
  decide +kernel
/-- Cell 16 at j = 2517: u = 27811 + 2517*131072 = 329936035, B = 190043156242, arrivals 98/136. -/
theorem cell16_arrivals :
    iter 98 190043156242 = 1 ∧ iter 136 1710388406177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190043156242 ↔ P 1710388406177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 135, value 2. -/
theorem cell16_meet : iter 135 190043156242 = iter 135 1710388406177 := by
  decide +kernel
/-- Cell 17 at j = 2517: u = 224419 + 2517*262144 = 660040867, B = 380183539474, arrivals 202/202. -/
theorem cell17_arrivals :
    iter 202 380183539474 = 1 ∧ iter 202 3421651855265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380183539474 ↔ P 3421651855265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 67, value 14321387. -/
theorem cell17_meet : iter 67 380183539474 = iter 67 3421651855265 := by
  decide +kernel
/-- Cell 18 at j = 2517: u = 93347 + 2517*524288 = 1319726243, B = 760162316050, arrivals 152/241. -/
theorem cell18_arrivals :
    iter 152 760162316050 = 1 ∧ iter 241 6841460844449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 760162316050 ↔ P 6841460844449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 760162316050 ≠ iter k 6841460844449 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2517: u = 409824419 + 2517*452984832 = 1140572646563, B = 656969844420370, arrivals 170/181. -/
theorem cell28_arrivals :
    iter 170 656969844420370 = 1 ∧ iter 181 5912728599783329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 656969844420370 ↔ P 5912728599783329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 656969844420370 ≠ iter k 5912728599783329 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2517: [3, 4, 5, 6, 10, 11, 12, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 23203090 ≠ iter k 208827809 ∧
    iter k 46404370 ≠ iter k 417639329 ∧
    iter k 92788498 ≠ iter k 835096481 ∧
    iter k 185630482 ≠ iter k 1670674337 ∧
    iter k 2969267986 ≠ iter k 26723411873 ∧
    iter k 5939031826 ≠ iter k 53451286433 ∧
    iter k 11880918802 ≠ iter k 106928269217 ∧
    iter k 23755255570 ≠ iter k 213797300129 ∧
    iter k 760162316050 ≠ iter k 6841460844449 ∧
    iter k 656969844420370 ≠ iter k 5912728599783329 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2517

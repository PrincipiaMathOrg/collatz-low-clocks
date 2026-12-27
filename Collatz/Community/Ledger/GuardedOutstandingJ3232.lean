set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3232.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3232, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3232 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3232.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3232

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










/-- Cell 0 at j = 3232: u = 0 + 3232*2 = 6464, B = 3723346, arrivals 95/133. -/
theorem cell0_arrivals :
    iter 95 3723346 = 1 ∧ iter 133 33510113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3723346 ↔ P 33510113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 132, value 2. -/
theorem cell0_meet : iter 132 3723346 = iter 132 33510113 := by
  decide +kernel
/-- Cell 1 at j = 3232: u = 1 + 3232*4 = 12929, B = 7447186, arrivals 58/172. -/
theorem cell1_arrivals :
    iter 58 7447186 = 1 ∧ iter 172 67024673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7447186 ↔ P 67024673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 171, value 2. -/
theorem cell1_meet : iter 171 7447186 = iter 171 67024673 := by
  decide +kernel
/-- Cell 2 at j = 3232: u = 7 + 3232*8 = 25863, B = 14897170, arrivals 116/97. -/
theorem cell2_arrivals :
    iter 116 14897170 = 1 ∧ iter 97 134074529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14897170 ↔ P 134074529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14897170 ≠ iter k 134074529 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3232: u = 11 + 3232*16 = 51723, B = 29792530, arrivals 201/201. -/
theorem cell3_arrivals :
    iter 201 29792530 = 1 ∧ iter 201 268132769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29792530 ↔ P 268132769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 53, value 681014. -/
theorem cell3_meet : iter 53 29792530 = iter 53 268132769 := by
  decide +kernel
/-- Cell 4 at j = 3232: u = 19 + 3232*32 = 103443, B = 59583250, arrivals 126/129. -/
theorem cell4_arrivals :
    iter 126 59583250 = 1 ∧ iter 129 536249249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59583250 ↔ P 536249249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 59583250 ≠ iter k 536249249 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3232: u = 3 + 3232*64 = 206851, B = 119146258, arrivals 138/127. -/
theorem cell5_arrivals :
    iter 138 119146258 = 1 ∧ iter 127 1072316321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119146258 ↔ P 1072316321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 119146258 ≠ iter k 1072316321 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3232: u = 99 + 3232*128 = 413795, B = 238346002, arrivals 120/177. -/
theorem cell6_arrivals :
    iter 120 238346002 = 1 ∧ iter 177 2145114017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238346002 ↔ P 2145114017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 238346002 ≠ iter k 2145114017 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3232: u = 35 + 3232*256 = 827427, B = 476598034, arrivals 178/178. -/
theorem cell7_arrivals :
    iter 178 476598034 = 1 ∧ iter 178 4289382305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476598034 ↔ P 4289382305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 47713619. -/
theorem cell7_meet : iter 16 476598034 = iter 16 4289382305 := by
  decide +kernel
/-- Cell 8 at j = 3232: u = 419 + 3232*512 = 1655203, B = 953397010, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 953397010 = 1 ∧ iter 130 8580573089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 953397010 ↔ P 8580573089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 71585516. -/
theorem cell8_meet : iter 18 953397010 = iter 18 8580573089 := by
  decide +kernel
/-- Cell 9 at j = 3232: u = 675 + 3232*1024 = 3310243, B = 1906700050, arrivals 207/207. -/
theorem cell9_arrivals :
    iter 207 1906700050 = 1 ∧ iter 207 17160300449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1906700050 ↔ P 17160300449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 41, value 1007759. -/
theorem cell9_meet : iter 41 1906700050 = iter 41 17160300449 := by
  decide +kernel
/-- Cell 10 at j = 3232: u = 163 + 3232*2048 = 6619299, B = 3812716306, arrivals 124/143. -/
theorem cell10_arrivals :
    iter 124 3812716306 = 1 ∧ iter 143 34314446753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3812716306 ↔ P 34314446753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3812716306 ≠ iter k 34314446753 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3232: u = 1187 + 3232*4096 = 13239459, B = 7625928466, arrivals 125/182. -/
theorem cell11_arrivals :
    iter 125 7625928466 = 1 ∧ iter 182 68633356193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7625928466 ↔ P 68633356193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7625928466 ≠ iter k 68633356193 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3232: u = 7331 + 3232*8192 = 26483875, B = 15254712082, arrivals 107/256. -/
theorem cell12_arrivals :
    iter 107 15254712082 = 1 ∧ iter 256 137292408737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15254712082 ↔ P 137292408737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15254712082 ≠ iter k 137292408737 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3232: u = 3235 + 3232*16384 = 52956323, B = 30502842130, arrivals 135/203. -/
theorem cell13_arrivals :
    iter 135 30502842130 = 1 ∧ iter 203 274525579169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30502842130 ↔ P 274525579169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 202, value 2. -/
theorem cell13_meet : iter 202 30502842130 = iter 202 274525579169 := by
  decide +kernel
/-- Cell 14 at j = 3232: u = 11427 + 3232*32768 = 105917603, B = 61008539410, arrivals 174/174. -/
theorem cell14_arrivals :
    iter 174 61008539410 = 1 ∧ iter 174 549076854689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61008539410 ↔ P 549076854689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 32, value 203821310. -/
theorem cell14_meet : iter 32 61008539410 = iter 32 549076854689 := by
  decide +kernel
/-- Cell 16 at j = 3232: u = 27811 + 3232*131072 = 423652515, B = 244023848722, arrivals 114/114. -/
theorem cell16_arrivals :
    iter 114 244023848722 = 1 ∧ iter 114 2196214638497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244023848722 ↔ P 2196214638497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 48, value 734554205. -/
theorem cell16_meet : iter 48 244023848722 = iter 48 2196214638497 := by
  decide +kernel
/-- Cell 17 at j = 3232: u = 224419 + 3232*262144 = 847473827, B = 488144924434, arrivals 215/215. -/
theorem cell17_arrivals :
    iter 215 488144924434 = 1 ∧ iter 215 4393304319905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488144924434 ↔ P 4393304319905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 102, value 69113. -/
theorem cell17_meet : iter 102 488144924434 = iter 102 4393304319905 := by
  decide +kernel
/-- Cell 18 at j = 3232: u = 93347 + 3232*524288 = 1694592163, B = 976085085970, arrivals 140/178. -/
theorem cell18_arrivals :
    iter 140 976085085970 = 1 ∧ iter 178 8784765773729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 976085085970 ↔ P 8784765773729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 177, value 2. -/
theorem cell18_meet : iter 177 976085085970 = iter 177 8784765773729 := by
  decide +kernel
/-- Cell 28 at j = 3232: u = 409824419 + 3232*452984832 = 1464456801443, B = 843527117631250, arrivals 156/313. -/
theorem cell28_arrivals :
    iter 156 843527117631250 = 1 ∧ iter 313 7591744058681249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 843527117631250 ↔ P 7591744058681249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 843527117631250 ≠ iter k 7591744058681249 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3232: [2, 4, 5, 6, 10, 11, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14897170 ≠ iter k 134074529 ∧
    iter k 59583250 ≠ iter k 536249249 ∧
    iter k 119146258 ≠ iter k 1072316321 ∧
    iter k 238346002 ≠ iter k 2145114017 ∧
    iter k 3812716306 ≠ iter k 34314446753 ∧
    iter k 7625928466 ≠ iter k 68633356193 ∧
    iter k 15254712082 ≠ iter k 137292408737 ∧
    iter k 843527117631250 ≠ iter k 7591744058681249 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3232

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2279.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2279, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2279 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2279.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2279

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










/-- Cell 0 at j = 2279: u = 0 + 2279*2 = 4558, B = 2625490, arrivals 85/85. -/
theorem cell0_arrivals :
    iter 85 2625490 = 1 ∧ iter 85 23629409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2625490 ↔ P 23629409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 19, value 887105. -/
theorem cell0_meet : iter 19 2625490 = iter 19 23629409 := by
  decide +kernel
/-- Cell 1 at j = 2279: u = 1 + 2279*4 = 9117, B = 5251474, arrivals 105/170. -/
theorem cell1_arrivals :
    iter 105 5251474 = 1 ∧ iter 170 47263265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5251474 ↔ P 47263265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5251474 ≠ iter k 47263265 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2279: u = 7 + 2279*8 = 18239, B = 10505746, arrivals 125/201. -/
theorem cell2_arrivals :
    iter 125 10505746 = 1 ∧ iter 201 94551713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10505746 ↔ P 94551713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 200, value 2. -/
theorem cell2_meet : iter 200 10505746 = iter 200 94551713 := by
  decide +kernel
/-- Cell 3 at j = 2279: u = 11 + 2279*16 = 36475, B = 21009682, arrivals 126/164. -/
theorem cell3_arrivals :
    iter 126 21009682 = 1 ∧ iter 164 189087137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21009682 ↔ P 189087137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 163, value 2. -/
theorem cell3_meet : iter 163 21009682 = iter 163 189087137 := by
  decide +kernel
/-- Cell 4 at j = 2279: u = 19 + 2279*32 = 72947, B = 42017554, arrivals 119/103. -/
theorem cell4_arrivals :
    iter 119 42017554 = 1 ∧ iter 103 378157985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42017554 ↔ P 378157985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 118, value 2. -/
theorem cell4_meet : iter 118 42017554 = iter 118 378157985 := by
  decide +kernel
/-- Cell 5 at j = 2279: u = 3 + 2279*64 = 145859, B = 84014866, arrivals 166/166. -/
theorem cell5_arrivals :
    iter 166 84014866 = 1 ∧ iter 166 756133793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84014866 ↔ P 756133793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 40, value 2397863. -/
theorem cell5_meet : iter 40 84014866 = iter 40 756133793 := by
  decide +kernel
/-- Cell 6 at j = 2279: u = 99 + 2279*128 = 291811, B = 168083218, arrivals 105/91. -/
theorem cell6_arrivals :
    iter 105 168083218 = 1 ∧ iter 91 1512748961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168083218 ↔ P 1512748961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 104, value 2. -/
theorem cell6_meet : iter 104 168083218 = iter 104 1512748961 := by
  decide +kernel
/-- Cell 7 at j = 2279: u = 35 + 2279*256 = 583459, B = 336072466, arrivals 92/92. -/
theorem cell7_arrivals :
    iter 92 336072466 = 1 ∧ iter 92 3024652193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336072466 ↔ P 3024652193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 65, value 209. -/
theorem cell7_meet : iter 65 336072466 = iter 65 3024652193 := by
  decide +kernel
/-- Cell 8 at j = 2279: u = 419 + 2279*512 = 1167267, B = 672345874, arrivals 169/123. -/
theorem cell8_arrivals :
    iter 169 672345874 = 1 ∧ iter 123 6051112865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 672345874 ↔ P 6051112865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 168, value 2. -/
theorem cell8_meet : iter 168 672345874 = iter 168 6051112865 := by
  decide +kernel
/-- Cell 9 at j = 2279: u = 675 + 2279*1024 = 2334371, B = 1344597778, arrivals 94/178. -/
theorem cell9_arrivals :
    iter 94 1344597778 = 1 ∧ iter 178 12101380001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1344597778 ↔ P 12101380001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 177, value 2. -/
theorem cell9_meet : iter 177 1344597778 = iter 177 12101380001 := by
  decide +kernel
/-- Cell 10 at j = 2279: u = 163 + 2279*2048 = 4667555, B = 2688511762, arrivals 179/141. -/
theorem cell10_arrivals :
    iter 179 2688511762 = 1 ∧ iter 141 24196605857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2688511762 ↔ P 24196605857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 178, value 2. -/
theorem cell10_meet : iter 178 2688511762 = iter 178 24196605857 := by
  decide +kernel
/-- Cell 11 at j = 2279: u = 1187 + 2279*4096 = 9335971, B = 5377519378, arrivals 88/134. -/
theorem cell11_arrivals :
    iter 88 5377519378 = 1 ∧ iter 134 48397674401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5377519378 ↔ P 48397674401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 133, value 2. -/
theorem cell11_meet : iter 133 5377519378 = iter 133 48397674401 := by
  decide +kernel
/-- Cell 12 at j = 2279: u = 7331 + 2279*8192 = 18676899, B = 10757893906, arrivals 143/211. -/
theorem cell12_arrivals :
    iter 143 10757893906 = 1 ∧ iter 211 96821045153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10757893906 ↔ P 96821045153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 210, value 2. -/
theorem cell12_meet : iter 210 10757893906 = iter 210 96821045153 := by
  decide +kernel
/-- Cell 13 at j = 2279: u = 3235 + 2279*16384 = 37342371, B = 21509205778, arrivals 174/128. -/
theorem cell13_arrivals :
    iter 174 21509205778 = 1 ∧ iter 128 193582852001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21509205778 ↔ P 193582852001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 173, value 2. -/
theorem cell13_meet : iter 173 21509205778 = iter 173 193582852001 := by
  decide +kernel
/-- Cell 14 at j = 2279: u = 11427 + 2279*32768 = 74689699, B = 43021266706, arrivals 145/232. -/
theorem cell14_arrivals :
    iter 145 43021266706 = 1 ∧ iter 232 387191400353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43021266706 ↔ P 387191400353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 43021266706 ≠ iter k 387191400353 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2279: u = 27811 + 2279*131072 = 298740899, B = 172074757906, arrivals 139/120. -/
theorem cell16_arrivals :
    iter 139 172074757906 = 1 ∧ iter 120 1548672821153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172074757906 ↔ P 1548672821153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 172074757906 ≠ iter k 1548672821153 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2279: u = 224419 + 2279*262144 = 597650595, B = 344246742802, arrivals 197/132. -/
theorem cell17_arrivals :
    iter 197 344246742802 = 1 ∧ iter 132 3098220685217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344246742802 ↔ P 3098220685217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 344246742802 ≠ iter k 3098220685217 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2279: u = 93347 + 2279*524288 = 1194945699, B = 688288722706, arrivals 179/217. -/
theorem cell18_arrivals :
    iter 179 688288722706 = 1 ∧ iter 217 6194598504353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 688288722706 ↔ P 6194598504353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 216, value 2. -/
theorem cell18_meet : iter 216 688288722706 = iter 216 6194598504353 := by
  decide +kernel
/-- Cell 28 at j = 2279: u = 409824419 + 2279*452984832 = 1032762256547, B = 594871059771154, arrivals 138/138. -/
theorem cell28_arrivals :
    iter 138 594871059771154 = 1 ∧ iter 138 5353839537940385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594871059771154 ↔ P 5353839537940385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 34934485313. -/
theorem cell28_meet : iter 41 594871059771154 = iter 41 5353839537940385 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2279: [1, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5251474 ≠ iter k 47263265 ∧
    iter k 43021266706 ≠ iter k 387191400353 ∧
    iter k 172074757906 ≠ iter k 1548672821153 ∧
    iter k 344246742802 ≠ iter k 3098220685217 :=
  ⟨cell1_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2279

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1265.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1265, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1265 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1265.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1265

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










/-- Cell 0 at j = 1265: u = 0 + 1265*2 = 2530, B = 1457362, arrivals 100/130. -/
theorem cell0_arrivals :
    iter 100 1457362 = 1 ∧ iter 130 13116257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1457362 ↔ P 13116257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 1457362 = iter 129 13116257 := by
  decide +kernel
/-- Cell 1 at j = 1265: u = 1 + 1265*4 = 5061, B = 2915218, arrivals 63/120. -/
theorem cell1_arrivals :
    iter 63 2915218 = 1 ∧ iter 120 26236961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2915218 ↔ P 26236961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2915218 ≠ iter k 26236961 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1265: u = 7 + 1265*8 = 10127, B = 5833234, arrivals 159/178. -/
theorem cell2_arrivals :
    iter 159 5833234 = 1 ∧ iter 178 52499105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5833234 ↔ P 52499105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5833234 ≠ iter k 52499105 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1265: u = 11 + 1265*16 = 20251, B = 11664658, arrivals 68/117. -/
theorem cell3_arrivals :
    iter 68 11664658 = 1 ∧ iter 117 104981921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11664658 ↔ P 104981921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11664658 ≠ iter k 104981921 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1265: u = 19 + 1265*32 = 40499, B = 23327506, arrivals 161/161. -/
theorem cell4_arrivals :
    iter 161 23327506 = 1 ∧ iter 161 209947553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23327506 ↔ P 209947553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 28, value 415649. -/
theorem cell4_meet : iter 28 23327506 = iter 28 209947553 := by
  decide +kernel
/-- Cell 5 at j = 1265: u = 3 + 1265*64 = 80963, B = 46634770, arrivals 97/105. -/
theorem cell5_arrivals :
    iter 97 46634770 = 1 ∧ iter 105 419712929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46634770 ↔ P 419712929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 104, value 2. -/
theorem cell5_meet : iter 104 46634770 = iter 104 419712929 := by
  decide +kernel
/-- Cell 6 at j = 1265: u = 99 + 1265*128 = 162019, B = 93323026, arrivals 144/144. -/
theorem cell6_arrivals :
    iter 144 93323026 = 1 ∧ iter 144 839907233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93323026 ↔ P 839907233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 78, value 47. -/
theorem cell6_meet : iter 78 93323026 = iter 78 839907233 := by
  decide +kernel
/-- Cell 7 at j = 1265: u = 35 + 1265*256 = 323875, B = 186552082, arrivals 191/191. -/
theorem cell7_arrivals :
    iter 191 186552082 = 1 ∧ iter 191 1678968737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186552082 ↔ P 1678968737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 28014410. -/
theorem cell7_meet : iter 17 186552082 = iter 17 1678968737 := by
  decide +kernel
/-- Cell 8 at j = 1265: u = 419 + 1265*512 = 648099, B = 373305106, arrivals 146/146. -/
theorem cell8_arrivals :
    iter 146 373305106 = 1 ∧ iter 146 3359745953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373305106 ↔ P 3359745953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 31533185. -/
theorem cell8_meet : iter 21 373305106 = iter 21 3359745953 := by
  decide +kernel
/-- Cell 9 at j = 1265: u = 675 + 1265*1024 = 1296035, B = 746516242, arrivals 74/74. -/
theorem cell9_arrivals :
    iter 74 746516242 = 1 ∧ iter 74 6718646177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 746516242 ↔ P 6718646177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 31529216. -/
theorem cell9_meet : iter 22 746516242 = iter 22 6718646177 := by
  decide +kernel
/-- Cell 10 at j = 1265: u = 163 + 1265*2048 = 2590883, B = 1492348690, arrivals 194/186. -/
theorem cell10_arrivals :
    iter 194 1492348690 = 1 ∧ iter 186 13431138209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1492348690 ↔ P 13431138209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 193, value 2. -/
theorem cell10_meet : iter 193 1492348690 = iter 193 13431138209 := by
  decide +kernel
/-- Cell 11 at j = 1265: u = 1187 + 1265*4096 = 5182627, B = 2985193234, arrivals 111/149. -/
theorem cell11_arrivals :
    iter 111 2985193234 = 1 ∧ iter 149 26866739105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2985193234 ↔ P 26866739105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 148, value 2. -/
theorem cell11_meet : iter 148 2985193234 = iter 148 26866739105 := by
  decide +kernel
/-- Cell 12 at j = 1265: u = 7331 + 1265*8192 = 10370211, B = 5973241618, arrivals 104/150. -/
theorem cell12_arrivals :
    iter 104 5973241618 = 1 ∧ iter 150 53759174561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5973241618 ↔ P 53759174561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 149, value 2. -/
theorem cell12_meet : iter 149 5973241618 = iter 149 53759174561 := by
  decide +kernel
/-- Cell 13 at j = 1265: u = 3235 + 1265*16384 = 20728995, B = 11939901202, arrivals 208/132. -/
theorem cell13_arrivals :
    iter 208 11939901202 = 1 ∧ iter 132 107459110817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11939901202 ↔ P 107459110817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 207, value 2. -/
theorem cell13_meet : iter 207 11939901202 = iter 207 107459110817 := by
  decide +kernel
/-- Cell 14 at j = 1265: u = 11427 + 1265*32768 = 41462947, B = 23882657554, arrivals 209/209. -/
theorem cell14_arrivals :
    iter 209 23882657554 = 1 ∧ iter 209 214943917985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23882657554 ↔ P 214943917985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 114, value 438716. -/
theorem cell14_meet : iter 114 23882657554 = iter 114 214943917985 := by
  decide +kernel
/-- Cell 16 at j = 1265: u = 27811 + 1265*131072 = 165833891, B = 95520321298, arrivals 81/116. -/
theorem cell16_arrivals :
    iter 81 95520321298 = 1 ∧ iter 116 859682891681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95520321298 ↔ P 859682891681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 95520321298 ≠ iter k 859682891681 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1265: u = 224419 + 1265*262144 = 331836579, B = 191137869586, arrivals 131/109. -/
theorem cell17_arrivals :
    iter 131 191137869586 = 1 ∧ iter 109 1720240826273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191137869586 ↔ P 1720240826273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 130, value 2. -/
theorem cell17_meet : iter 130 191137869586 = iter 130 1720240826273 := by
  decide +kernel
/-- Cell 18 at j = 1265: u = 93347 + 1265*524288 = 663317667, B = 382070976274, arrivals 148/194. -/
theorem cell18_arrivals :
    iter 148 382070976274 = 1 ∧ iter 194 3438638786465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382070976274 ↔ P 3438638786465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 193, value 2. -/
theorem cell18_meet : iter 193 382070976274 = iter 193 3438638786465 := by
  decide +kernel
/-- Cell 28 at j = 1265: u = 409824419 + 1265*452984832 = 573435636899, B = 330298926853906, arrivals 207/226. -/
theorem cell28_arrivals :
    iter 207 330298926853906 = 1 ∧ iter 226 2972690341685153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330298926853906 ↔ P 2972690341685153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 330298926853906 ≠ iter k 2972690341685153 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1265: [1, 2, 3, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2915218 ≠ iter k 26236961 ∧
    iter k 5833234 ≠ iter k 52499105 ∧
    iter k 11664658 ≠ iter k 104981921 ∧
    iter k 95520321298 ≠ iter k 859682891681 ∧
    iter k 330298926853906 ≠ iter k 2972690341685153 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1265

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 461.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 461, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 461 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 461.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ461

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










/-- Cell 0 at j = 461: u = 0 + 461*2 = 922, B = 531154, arrivals 97/70. -/
theorem cell0_arrivals :
    iter 97 531154 = 1 ∧ iter 70 4780385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531154 ↔ P 4780385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 531154 ≠ iter k 4780385 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 461: u = 1 + 461*4 = 1845, B = 1062802, arrivals 128/101. -/
theorem cell1_arrivals :
    iter 128 1062802 = 1 ∧ iter 101 9565217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1062802 ↔ P 9565217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1062802 ≠ iter k 9565217 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 461: u = 7 + 461*8 = 3695, B = 2128402, arrivals 129/156. -/
theorem cell2_arrivals :
    iter 129 2128402 = 1 ∧ iter 156 19155617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2128402 ↔ P 19155617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2128402 ≠ iter k 19155617 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 461: u = 11 + 461*16 = 7387, B = 4254994, arrivals 214/130. -/
theorem cell3_arrivals :
    iter 214 4254994 = 1 ∧ iter 130 38294945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4254994 ↔ P 38294945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 213, value 2. -/
theorem cell3_meet : iter 213 4254994 = iter 213 38294945 := by
  decide +kernel
/-- Cell 4 at j = 461: u = 19 + 461*32 = 14771, B = 8508178, arrivals 74/131. -/
theorem cell4_arrivals :
    iter 74 8508178 = 1 ∧ iter 131 76573601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8508178 ↔ P 76573601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8508178 ≠ iter k 76573601 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 461: u = 3 + 461*64 = 29507, B = 16996114, arrivals 224/132. -/
theorem cell5_arrivals :
    iter 224 16996114 = 1 ∧ iter 132 152965025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16996114 ↔ P 152965025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 223, value 2. -/
theorem cell5_meet : iter 223 16996114 = iter 223 152965025 := by
  decide +kernel
/-- Cell 6 at j = 461: u = 99 + 461*128 = 59107, B = 34045714, arrivals 179/95. -/
theorem cell6_arrivals :
    iter 179 34045714 = 1 ∧ iter 95 306411425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34045714 ↔ P 306411425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 178, value 2. -/
theorem cell6_meet : iter 178 34045714 = iter 178 306411425 := by
  decide +kernel
/-- Cell 7 at j = 461: u = 35 + 461*256 = 118051, B = 67997458, arrivals 180/77. -/
theorem cell7_arrivals :
    iter 180 67997458 = 1 ∧ iter 77 611977121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67997458 ↔ P 611977121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 67997458 ≠ iter k 611977121 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 461: u = 419 + 461*512 = 236451, B = 136195858, arrivals 162/105. -/
theorem cell8_arrivals :
    iter 162 136195858 = 1 ∧ iter 105 1225762721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136195858 ↔ P 1225762721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 136195858 ≠ iter k 1225762721 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 461: u = 675 + 461*1024 = 472739, B = 272297746, arrivals 79/277. -/
theorem cell9_arrivals :
    iter 79 272297746 = 1 ∧ iter 277 2450679713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272297746 ↔ P 2450679713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 276, value 2. -/
theorem cell9_meet : iter 276 272297746 = iter 276 2450679713 := by
  decide +kernel
/-- Cell 10 at j = 461: u = 163 + 461*2048 = 944291, B = 543911698, arrivals 137/229. -/
theorem cell10_arrivals :
    iter 137 543911698 = 1 ∧ iter 229 4895205281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543911698 ↔ P 4895205281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 228, value 2. -/
theorem cell10_meet : iter 228 543911698 = iter 228 4895205281 := by
  decide +kernel
/-- Cell 11 at j = 461: u = 1187 + 461*4096 = 1889443, B = 1088319250, arrivals 157/138. -/
theorem cell11_arrivals :
    iter 157 1088319250 = 1 ∧ iter 138 9794873249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1088319250 ↔ P 9794873249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1088319250 ≠ iter k 9794873249 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 461: u = 7331 + 461*8192 = 3783843, B = 2179493650, arrivals 139/231. -/
theorem cell12_arrivals :
    iter 139 2179493650 = 1 ∧ iter 231 19615442849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2179493650 ↔ P 19615442849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 230, value 2. -/
theorem cell12_meet : iter 230 2179493650 = iter 230 19615442849 := by
  decide +kernel
/-- Cell 13 at j = 461: u = 3235 + 461*16384 = 7556259, B = 4352405266, arrivals 140/224. -/
theorem cell13_arrivals :
    iter 140 4352405266 = 1 ∧ iter 224 39171647393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4352405266 ↔ P 39171647393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 223, value 2. -/
theorem cell13_meet : iter 223 4352405266 = iter 223 39171647393 := by
  decide +kernel
/-- Cell 14 at j = 461: u = 11427 + 461*32768 = 15117475, B = 8707665682, arrivals 114/111. -/
theorem cell14_arrivals :
    iter 114 8707665682 = 1 ∧ iter 111 78368991137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8707665682 ↔ P 78368991137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 8707665682 ≠ iter k 78368991137 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 461: u = 27811 + 461*131072 = 60452003, B = 34820353810, arrivals 151/143. -/
theorem cell16_arrivals :
    iter 151 34820353810 = 1 ∧ iter 143 313383184289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34820353810 ↔ P 313383184289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 150, value 2. -/
theorem cell16_meet : iter 150 34820353810 = iter 150 313383184289 := by
  decide +kernel
/-- Cell 17 at j = 461: u = 224419 + 461*262144 = 121072803, B = 69737934610, arrivals 171/198. -/
theorem cell17_arrivals :
    iter 171 69737934610 = 1 ∧ iter 198 627641411489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69737934610 ↔ P 627641411489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 69737934610 ≠ iter k 627641411489 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 461: u = 93347 + 461*524288 = 241790115, B = 139271106322, arrivals 172/167. -/
theorem cell18_arrivals :
    iter 172 139271106322 = 1 ∧ iter 167 1253439956897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139271106322 ↔ P 1253439956897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 139271106322 ≠ iter k 1253439956897 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 461: u = 409824419 + 461*452984832 = 209235831971, B = 120519839215378, arrivals 215/234. -/
theorem cell28_arrivals :
    iter 215 120519839215378 = 1 ∧ iter 234 1084678552938401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120519839215378 ↔ P 1084678552938401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 120519839215378 ≠ iter k 1084678552938401 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 461: [0, 1, 2, 4, 7, 8, 11, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 531154 ≠ iter k 4780385 ∧
    iter k 1062802 ≠ iter k 9565217 ∧
    iter k 2128402 ≠ iter k 19155617 ∧
    iter k 8508178 ≠ iter k 76573601 ∧
    iter k 67997458 ≠ iter k 611977121 ∧
    iter k 136195858 ≠ iter k 1225762721 ∧
    iter k 1088319250 ≠ iter k 9794873249 ∧
    iter k 8707665682 ≠ iter k 78368991137 ∧
    iter k 69737934610 ≠ iter k 627641411489 ∧
    iter k 139271106322 ≠ iter k 1253439956897 ∧
    iter k 120519839215378 ≠ iter k 1084678552938401 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ461

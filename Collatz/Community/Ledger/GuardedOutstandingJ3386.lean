set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3386.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3386, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3386 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3386.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3386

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










/-- Cell 0 at j = 3386: u = 0 + 3386*2 = 6772, B = 3900754, arrivals 133/149. -/
theorem cell0_arrivals :
    iter 133 3900754 = 1 ∧ iter 149 35106785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3900754 ↔ P 35106785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 3900754 = iter 148 35106785 := by
  decide +kernel
/-- Cell 1 at j = 3386: u = 1 + 3386*4 = 13545, B = 7802002, arrivals 150/104. -/
theorem cell1_arrivals :
    iter 150 7802002 = 1 ∧ iter 104 70218017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7802002 ↔ P 70218017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 149, value 2. -/
theorem cell1_meet : iter 149 7802002 = iter 149 70218017 := by
  decide +kernel
/-- Cell 2 at j = 3386: u = 7 + 3386*8 = 27095, B = 15606802, arrivals 70/135. -/
theorem cell2_arrivals :
    iter 70 15606802 = 1 ∧ iter 135 140461217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15606802 ↔ P 140461217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15606802 ≠ iter k 140461217 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3386: u = 11 + 3386*16 = 54187, B = 31211794, arrivals 136/120. -/
theorem cell3_arrivals :
    iter 136 31211794 = 1 ∧ iter 120 280906145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31211794 ↔ P 280906145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 2. -/
theorem cell3_meet : iter 135 31211794 = iter 135 280906145 := by
  decide +kernel
/-- Cell 4 at j = 3386: u = 19 + 3386*32 = 108371, B = 62421778, arrivals 126/145. -/
theorem cell4_arrivals :
    iter 126 62421778 = 1 ∧ iter 145 561796001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62421778 ↔ P 561796001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 62421778 ≠ iter k 561796001 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3386: u = 3 + 3386*64 = 216707, B = 124823314, arrivals 184/184. -/
theorem cell5_arrivals :
    iter 184 124823314 = 1 ∧ iter 184 1123409825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124823314 ↔ P 1123409825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 62, value 4062575. -/
theorem cell5_meet : iter 62 124823314 = iter 62 1123409825 := by
  decide +kernel
/-- Cell 6 at j = 3386: u = 99 + 3386*128 = 433507, B = 249700114, arrivals 296/296. -/
theorem cell6_arrivals :
    iter 296 249700114 = 1 ∧ iter 296 2247301025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249700114 ↔ P 2247301025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 38, value 28506674. -/
theorem cell6_meet : iter 38 249700114 = iter 38 2247301025 := by
  decide +kernel
/-- Cell 7 at j = 3386: u = 35 + 3386*256 = 866851, B = 499306258, arrivals 129/110. -/
theorem cell7_arrivals :
    iter 129 499306258 = 1 ∧ iter 110 4493756321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499306258 ↔ P 4493756321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 499306258 ≠ iter k 4493756321 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3386: u = 419 + 3386*512 = 1734051, B = 998813458, arrivals 222/298. -/
theorem cell8_arrivals :
    iter 222 998813458 = 1 ∧ iter 298 8989321121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 998813458 ↔ P 8989321121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 297, value 2. -/
theorem cell8_meet : iter 297 998813458 = iter 297 8989321121 := by
  decide +kernel
/-- Cell 9 at j = 3386: u = 675 + 3386*1024 = 3467939, B = 1997532946, arrivals 142/126. -/
theorem cell9_arrivals :
    iter 142 1997532946 = 1 ∧ iter 126 17977796513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1997532946 ↔ P 17977796513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 141, value 2. -/
theorem cell9_meet : iter 141 1997532946 = iter 141 17977796513 := by
  decide +kernel
/-- Cell 10 at j = 3386: u = 163 + 3386*2048 = 6934691, B = 3994382098, arrivals 159/113. -/
theorem cell10_arrivals :
    iter 159 3994382098 = 1 ∧ iter 113 35949438881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3994382098 ↔ P 35949438881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 3994382098 = iter 158 35949438881 := by
  decide +kernel
/-- Cell 11 at j = 3386: u = 1187 + 3386*4096 = 13870243, B = 7989260050, arrivals 236/236. -/
theorem cell11_arrivals :
    iter 236 7989260050 = 1 ∧ iter 236 71903340449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7989260050 ↔ P 71903340449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 213528332. -/
theorem cell11_meet : iter 29 7989260050 = iter 29 71903340449 := by
  decide +kernel
/-- Cell 12 at j = 3386: u = 7331 + 3386*8192 = 27745443, B = 15981375250, arrivals 145/161. -/
theorem cell12_arrivals :
    iter 145 15981375250 = 1 ∧ iter 161 143832377249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15981375250 ↔ P 143832377249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 160, value 2. -/
theorem cell12_meet : iter 160 15981375250 = iter 160 143832377249 := by
  decide +kernel
/-- Cell 13 at j = 3386: u = 3235 + 3386*16384 = 55479459, B = 31956168466, arrivals 116/227. -/
theorem cell13_arrivals :
    iter 116 31956168466 = 1 ∧ iter 227 287605516193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31956168466 ↔ P 287605516193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31956168466 ≠ iter k 287605516193 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3386: u = 11427 + 3386*32768 = 110963875, B = 63915192082, arrivals 117/163. -/
theorem cell14_arrivals :
    iter 117 63915192082 = 1 ∧ iter 163 575236728737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63915192082 ↔ P 575236728737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 162, value 2. -/
theorem cell14_meet : iter 162 63915192082 = iter 162 575236728737 := by
  decide +kernel
/-- Cell 16 at j = 3386: u = 27811 + 3386*131072 = 443837603, B = 255650459410, arrivals 165/138. -/
theorem cell16_arrivals :
    iter 165 255650459410 = 1 ∧ iter 138 2300854134689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255650459410 ↔ P 2300854134689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 255650459410 ≠ iter k 2300854134689 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3386: u = 224419 + 3386*262144 = 887844003, B = 511398145810, arrivals 139/166. -/
theorem cell17_arrivals :
    iter 139 511398145810 = 1 ∧ iter 166 4602583312289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511398145810 ↔ P 4602583312289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 511398145810 ≠ iter k 4602583312289 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3386: u = 93347 + 3386*524288 = 1775332515, B = 1022591528722, arrivals 140/167. -/
theorem cell18_arrivals :
    iter 140 1022591528722 = 1 ∧ iter 167 9203323758497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1022591528722 ↔ P 9203323758497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1022591528722 ≠ iter k 9203323758497 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3386: u = 409824419 + 3386*452984832 = 1534216465571, B = 883708684168978, arrivals 313/256. -/
theorem cell28_arrivals :
    iter 313 883708684168978 = 1 ∧ iter 256 7953378157520801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 883708684168978 ↔ P 7953378157520801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 883708684168978 ≠ iter k 7953378157520801 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3386: [2, 4, 7, 13, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15606802 ≠ iter k 140461217 ∧
    iter k 62421778 ≠ iter k 561796001 ∧
    iter k 499306258 ≠ iter k 4493756321 ∧
    iter k 31956168466 ≠ iter k 287605516193 ∧
    iter k 255650459410 ≠ iter k 2300854134689 ∧
    iter k 511398145810 ≠ iter k 4602583312289 ∧
    iter k 1022591528722 ≠ iter k 9203323758497 ∧
    iter k 883708684168978 ≠ iter k 7953378157520801 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3386

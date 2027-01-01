set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2519.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2519, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2519 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2519.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2519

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










/-- Cell 0 at j = 2519: u = 0 + 2519*2 = 5038, B = 2901970, arrivals 131/55. -/
theorem cell0_arrivals :
    iter 131 2901970 = 1 ∧ iter 55 26117729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2901970 ↔ P 26117729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 130, value 2. -/
theorem cell0_meet : iter 130 2901970 = iter 130 26117729 := by
  decide +kernel
/-- Cell 1 at j = 2519: u = 1 + 2519*4 = 10077, B = 5804434, arrivals 86/121. -/
theorem cell1_arrivals :
    iter 86 5804434 = 1 ∧ iter 121 52239905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5804434 ↔ P 52239905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5804434 ≠ iter k 52239905 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2519: u = 7 + 2519*8 = 20159, B = 11611666, arrivals 52/122. -/
theorem cell2_arrivals :
    iter 52 11611666 = 1 ∧ iter 122 104504993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11611666 ↔ P 104504993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 11611666 = iter 121 104504993 := by
  decide +kernel
/-- Cell 3 at j = 2519: u = 11 + 2519*16 = 40315, B = 23221522, arrivals 142/126. -/
theorem cell3_arrivals :
    iter 142 23221522 = 1 ∧ iter 126 208993697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23221522 ↔ P 208993697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 23221522 = iter 141 208993697 := by
  decide +kernel
/-- Cell 4 at j = 2519: u = 19 + 2519*32 = 80627, B = 46441234, arrivals 89/143. -/
theorem cell4_arrivals :
    iter 89 46441234 = 1 ∧ iter 143 417971105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46441234 ↔ P 417971105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 142, value 2. -/
theorem cell4_meet : iter 142 46441234 = iter 142 417971105 := by
  decide +kernel
/-- Cell 5 at j = 2519: u = 3 + 2519*64 = 161219, B = 92862226, arrivals 117/144. -/
theorem cell5_arrivals :
    iter 117 92862226 = 1 ∧ iter 144 835760033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92862226 ↔ P 835760033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 92862226 ≠ iter k 835760033 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2519: u = 99 + 2519*128 = 322531, B = 185777938, arrivals 164/145. -/
theorem cell6_arrivals :
    iter 164 185777938 = 1 ∧ iter 145 1672001441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185777938 ↔ P 1672001441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 185777938 ≠ iter k 1672001441 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2519: u = 35 + 2519*256 = 644899, B = 371461906, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 371461906 = 1 ∧ iter 127 3343157153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371461906 ↔ P 3343157153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 38, value 14135816. -/
theorem cell7_meet : iter 38 371461906 = iter 38 3343157153 := by
  decide +kernel
/-- Cell 8 at j = 2519: u = 419 + 2519*512 = 1290147, B = 743124754, arrivals 128/231. -/
theorem cell8_arrivals :
    iter 128 743124754 = 1 ∧ iter 231 6688122785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 743124754 ↔ P 6688122785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 743124754 ≠ iter k 6688122785 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2519: u = 675 + 2519*1024 = 2580131, B = 1486155538, arrivals 94/148. -/
theorem cell9_arrivals :
    iter 94 1486155538 = 1 ∧ iter 148 13375399841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1486155538 ↔ P 13375399841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 147, value 2. -/
theorem cell9_meet : iter 147 1486155538 = iter 147 13375399841 := by
  decide +kernel
/-- Cell 10 at j = 2519: u = 163 + 2519*2048 = 5159075, B = 2971627282, arrivals 92/92. -/
theorem cell10_arrivals :
    iter 92 2971627282 = 1 ∧ iter 92 26744645537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2971627282 ↔ P 26744645537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 42, value 87257. -/
theorem cell10_meet : iter 42 2971627282 = iter 42 26744645537 := by
  decide +kernel
/-- Cell 11 at j = 2519: u = 1187 + 2519*4096 = 10319011, B = 5943750418, arrivals 196/215. -/
theorem cell11_arrivals :
    iter 196 5943750418 = 1 ∧ iter 215 53493753761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5943750418 ↔ P 53493753761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5943750418 ≠ iter k 53493753761 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2519: u = 7331 + 2519*8192 = 20642979, B = 11890355986, arrivals 159/151. -/
theorem cell12_arrivals :
    iter 159 11890355986 = 1 ∧ iter 151 107013203873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11890355986 ↔ P 107013203873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 158, value 2. -/
theorem cell12_meet : iter 158 11890355986 = iter 158 107013203873 := by
  decide +kernel
/-- Cell 13 at j = 2519: u = 3235 + 2519*16384 = 41274531, B = 23774129938, arrivals 163/209. -/
theorem cell13_arrivals :
    iter 163 23774129938 = 1 ∧ iter 209 213967169441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23774129938 ↔ P 213967169441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 208, value 2. -/
theorem cell13_meet : iter 208 23774129938 = iter 208 213967169441 := by
  decide +kernel
/-- Cell 14 at j = 2519: u = 11427 + 2519*32768 = 82554019, B = 47551115026, arrivals 153/199. -/
theorem cell14_arrivals :
    iter 153 47551115026 = 1 ∧ iter 199 427960035233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47551115026 ↔ P 427960035233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 198, value 2. -/
theorem cell14_meet : iter 198 47551115026 = iter 198 427960035233 := by
  decide +kernel
/-- Cell 16 at j = 2519: u = 27811 + 2519*131072 = 330198179, B = 190194151186, arrivals 163/201. -/
theorem cell16_arrivals :
    iter 163 190194151186 = 1 ∧ iter 201 1711747360673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190194151186 ↔ P 1711747360673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 200, value 2. -/
theorem cell16_meet : iter 200 190194151186 = iter 200 1711747360673 := by
  decide +kernel
/-- Cell 17 at j = 2519: u = 224419 + 2519*262144 = 660565155, B = 380485529362, arrivals 156/240. -/
theorem cell17_arrivals :
    iter 156 380485529362 = 1 ∧ iter 240 3424369764257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380485529362 ↔ P 3424369764257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 239, value 2. -/
theorem cell17_meet : iter 239 380485529362 = iter 239 3424369764257 := by
  decide +kernel
/-- Cell 18 at j = 2519: u = 93347 + 2519*524288 = 1320774819, B = 760766295826, arrivals 138/222. -/
theorem cell18_arrivals :
    iter 138 760766295826 = 1 ∧ iter 222 6846896662433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 760766295826 ↔ P 6846896662433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 221, value 2. -/
theorem cell18_meet : iter 221 760766295826 = iter 221 6846896662433 := by
  decide +kernel
/-- Cell 28 at j = 2519: u = 409824419 + 2519*452984832 = 1141478616227, B = 657491682946834, arrivals 219/292. -/
theorem cell28_arrivals :
    iter 219 657491682946834 = 1 ∧ iter 292 5917425146521505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 657491682946834 ↔ P 5917425146521505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 657491682946834 ≠ iter k 5917425146521505 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2519: [1, 5, 6, 8, 11, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5804434 ≠ iter k 52239905 ∧
    iter k 92862226 ≠ iter k 835760033 ∧
    iter k 185777938 ≠ iter k 1672001441 ∧
    iter k 743124754 ≠ iter k 6688122785 ∧
    iter k 5943750418 ≠ iter k 53493753761 ∧
    iter k 657491682946834 ≠ iter k 5917425146521505 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2519

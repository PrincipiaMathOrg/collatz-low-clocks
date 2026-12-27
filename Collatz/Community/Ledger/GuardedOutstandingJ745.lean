set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 745.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 745, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 745 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 745.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ745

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










/-- Cell 0 at j = 745: u = 0 + 745*2 = 1490, B = 858322, arrivals 77/53. -/
theorem cell0_arrivals :
    iter 77 858322 = 1 ∧ iter 53 7724897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 858322 ↔ P 7724897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 76, value 2. -/
theorem cell0_meet : iter 76 858322 = iter 76 7724897 := by
  decide +kernel
/-- Cell 1 at j = 745: u = 1 + 745*4 = 2981, B = 1717138, arrivals 86/143. -/
theorem cell1_arrivals :
    iter 86 1717138 = 1 ∧ iter 143 15454241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1717138 ↔ P 15454241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1717138 ≠ iter k 15454241 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 745: u = 7 + 745*8 = 5967, B = 3437074, arrivals 87/117. -/
theorem cell2_arrivals :
    iter 87 3437074 = 1 ∧ iter 117 30933665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3437074 ↔ P 30933665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 116, value 2. -/
theorem cell2_meet : iter 116 3437074 = iter 116 30933665 := by
  decide +kernel
/-- Cell 3 at j = 745: u = 11 + 745*16 = 11931, B = 6872338, arrivals 164/88. -/
theorem cell3_arrivals :
    iter 164 6872338 = 1 ∧ iter 88 61851041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6872338 ↔ P 61851041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 163, value 2. -/
theorem cell3_meet : iter 163 6872338 = iter 163 61851041 := by
  decide +kernel
/-- Cell 4 at j = 745: u = 19 + 745*32 = 23859, B = 13742866, arrivals 89/146. -/
theorem cell4_arrivals :
    iter 89 13742866 = 1 ∧ iter 146 123685793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13742866 ↔ P 123685793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 13742866 ≠ iter k 123685793 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 745: u = 3 + 745*64 = 47683, B = 27465490, arrivals 166/120. -/
theorem cell5_arrivals :
    iter 166 27465490 = 1 ∧ iter 120 247189409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27465490 ↔ P 247189409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 165, value 2. -/
theorem cell5_meet : iter 165 27465490 = iter 165 247189409 := by
  decide +kernel
/-- Cell 6 at j = 745: u = 99 + 745*128 = 95459, B = 54984466, arrivals 110/110. -/
theorem cell6_arrivals :
    iter 110 54984466 = 1 ∧ iter 110 494860193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54984466 ↔ P 494860193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 2939132. -/
theorem cell6_meet : iter 28 54984466 = iter 28 494860193 := by
  decide +kernel
/-- Cell 7 at j = 745: u = 35 + 745*256 = 190755, B = 109874962, arrivals 92/92. -/
theorem cell7_arrivals :
    iter 92 109874962 = 1 ∧ iter 92 988874657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109874962 ↔ P 988874657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 16499855. -/
theorem cell7_meet : iter 17 109874962 = iter 17 988874657 := by
  decide +kernel
/-- Cell 8 at j = 745: u = 419 + 745*512 = 381859, B = 219950866, arrivals 134/134. -/
theorem cell8_arrivals :
    iter 134 219950866 = 1 ∧ iter 134 1979557793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219950866 ↔ P 1979557793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 12386207. -/
theorem cell8_meet : iter 20 219950866 = iter 20 1979557793 := by
  decide +kernel
/-- Cell 9 at j = 745: u = 675 + 745*1024 = 763555, B = 439807762, arrivals 132/132. -/
theorem cell9_arrivals :
    iter 132 439807762 = 1 ∧ iter 132 3958269857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439807762 ↔ P 3958269857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 12383561. -/
theorem cell9_meet : iter 21 439807762 = iter 21 3958269857 := by
  decide +kernel
/-- Cell 10 at j = 745: u = 163 + 745*2048 = 1525923, B = 878931730, arrivals 133/236. -/
theorem cell10_arrivals :
    iter 133 878931730 = 1 ∧ iter 236 7910385569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 878931730 ↔ P 7910385569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 878931730 ≠ iter k 7910385569 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 745: u = 1187 + 745*4096 = 3052707, B = 1758359314, arrivals 96/164. -/
theorem cell11_arrivals :
    iter 96 1758359314 = 1 ∧ iter 164 15825233825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1758359314 ↔ P 15825233825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 163, value 2. -/
theorem cell11_meet : iter 163 1758359314 = iter 163 15825233825 := by
  decide +kernel
/-- Cell 12 at j = 745: u = 7331 + 745*8192 = 6110371, B = 3519573778, arrivals 138/138. -/
theorem cell12_arrivals :
    iter 138 3519573778 = 1 ∧ iter 138 31676164001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3519573778 ↔ P 31676164001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 113, value 4790. -/
theorem cell12_meet : iter 113 3519573778 = iter 113 31676164001 := by
  decide +kernel
/-- Cell 13 at j = 745: u = 3235 + 745*16384 = 12209315, B = 7032565522, arrivals 136/155. -/
theorem cell13_arrivals :
    iter 136 7032565522 = 1 ∧ iter 155 63293089697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7032565522 ↔ P 63293089697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7032565522 ≠ iter k 63293089697 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 745: u = 11427 + 745*32768 = 24423587, B = 14067986194, arrivals 164/164. -/
theorem cell14_arrivals :
    iter 164 14067986194 = 1 ∧ iter 164 126611875745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14067986194 ↔ P 126611875745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 119, value 2693. -/
theorem cell14_meet : iter 119 14067986194 = iter 119 126611875745 := by
  decide +kernel
/-- Cell 16 at j = 745: u = 27811 + 745*131072 = 97676451, B = 56261635858, arrivals 101/139. -/
theorem cell16_arrivals :
    iter 101 56261635858 = 1 ∧ iter 139 506354722721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56261635858 ↔ P 506354722721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 138, value 2. -/
theorem cell16_meet : iter 138 56261635858 = iter 138 506354722721 := by
  decide +kernel
/-- Cell 17 at j = 745: u = 224419 + 745*262144 = 195521699, B = 112620498706, arrivals 140/140. -/
theorem cell17_arrivals :
    iter 140 112620498706 = 1 ∧ iter 140 1013584488353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112620498706 ↔ P 1013584488353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 85, value 318539. -/
theorem cell17_meet : iter 85 112620498706 = iter 85 1013584488353 := by
  decide +kernel
/-- Cell 18 at j = 745: u = 93347 + 745*524288 = 390687907, B = 225036234514, arrivals 152/225. -/
theorem cell18_arrivals :
    iter 152 225036234514 = 1 ∧ iter 225 2025326110625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225036234514 ↔ P 2025326110625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 225036234514 ≠ iter k 2025326110625 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 745: u = 409824419 + 745*452984832 = 337883524259, B = 194620909973266, arrivals 230/230. -/
theorem cell28_arrivals :
    iter 230 194620909973266 = 1 ∧ iter 230 1751588189759393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194620909973266 ↔ P 1751588189759393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 166, value 672605. -/
theorem cell28_meet : iter 166 194620909973266 = iter 166 1751588189759393 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 745: [1, 4, 10, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1717138 ≠ iter k 15454241 ∧
    iter k 13742866 ≠ iter k 123685793 ∧
    iter k 878931730 ≠ iter k 7910385569 ∧
    iter k 7032565522 ≠ iter k 63293089697 ∧
    iter k 225036234514 ≠ iter k 2025326110625 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell10_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ745

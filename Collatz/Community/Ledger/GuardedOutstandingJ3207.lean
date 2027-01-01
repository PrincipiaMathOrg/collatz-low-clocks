set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3207.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3207, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3207 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3207.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3207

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










/-- Cell 0 at j = 3207: u = 0 + 3207*2 = 6414, B = 3694546, arrivals 133/144. -/
theorem cell0_arrivals :
    iter 133 3694546 = 1 ∧ iter 144 33250913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3694546 ↔ P 33250913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3694546 ≠ iter k 33250913 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3207: u = 1 + 3207*4 = 12829, B = 7389586, arrivals 58/153. -/
theorem cell1_arrivals :
    iter 58 7389586 = 1 ∧ iter 153 66506273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7389586 ↔ P 66506273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7389586 ≠ iter k 66506273 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3207: u = 7 + 3207*8 = 25663, B = 14781970, arrivals 135/70. -/
theorem cell2_arrivals :
    iter 135 14781970 = 1 ∧ iter 70 133037729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14781970 ↔ P 133037729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14781970 ≠ iter k 133037729 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3207: u = 11 + 3207*16 = 51323, B = 29562130, arrivals 112/112. -/
theorem cell3_arrivals :
    iter 112 29562130 = 1 ∧ iter 112 266059169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29562130 ↔ P 266059169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 94, value 1073. -/
theorem cell3_meet : iter 94 29562130 = iter 94 266059169 := by
  decide +kernel
/-- Cell 4 at j = 3207: u = 19 + 3207*32 = 102643, B = 59122450, arrivals 110/202. -/
theorem cell4_arrivals :
    iter 110 59122450 = 1 ∧ iter 202 532102049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59122450 ↔ P 532102049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 201, value 2. -/
theorem cell4_meet : iter 201 59122450 = iter 201 532102049 := by
  decide +kernel
/-- Cell 5 at j = 3207: u = 3 + 3207*64 = 205251, B = 118224658, arrivals 130/222. -/
theorem cell5_arrivals :
    iter 130 118224658 = 1 ∧ iter 222 1064021921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118224658 ↔ P 1064021921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 221, value 2. -/
theorem cell5_meet : iter 221 118224658 = iter 221 1064021921 := by
  decide +kernel
/-- Cell 6 at j = 3207: u = 99 + 3207*128 = 410595, B = 236502802, arrivals 115/115. -/
theorem cell6_arrivals :
    iter 115 236502802 = 1 ∧ iter 115 2128525217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236502802 ↔ P 2128525217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 97, value 1073. -/
theorem cell6_meet : iter 97 236502802 = iter 97 2128525217 := by
  decide +kernel
/-- Cell 7 at j = 3207: u = 35 + 3207*256 = 821027, B = 472911634, arrivals 151/205. -/
theorem cell7_arrivals :
    iter 151 472911634 = 1 ∧ iter 205 4256204705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472911634 ↔ P 4256204705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 204, value 2. -/
theorem cell7_meet : iter 204 472911634 = iter 204 4256204705 := by
  decide +kernel
/-- Cell 8 at j = 3207: u = 419 + 3207*512 = 1642403, B = 946024210, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 946024210 = 1 ∧ iter 117 8514217889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 946024210 ↔ P 8514217889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 32, value 9481619. -/
theorem cell8_meet : iter 32 946024210 = iter 32 8514217889 := by
  decide +kernel
/-- Cell 9 at j = 3207: u = 675 + 3207*1024 = 3284643, B = 1891954450, arrivals 134/77. -/
theorem cell9_arrivals :
    iter 134 1891954450 = 1 ∧ iter 77 17027590049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1891954450 ↔ P 17027590049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1891954450 ≠ iter k 17027590049 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3207: u = 163 + 3207*2048 = 6568099, B = 3783225106, arrivals 208/143. -/
theorem cell10_arrivals :
    iter 208 3783225106 = 1 ∧ iter 143 34049025953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3783225106 ↔ P 34049025953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3783225106 ≠ iter k 34049025953 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3207: u = 1187 + 3207*4096 = 13137059, B = 7566946066, arrivals 171/144. -/
theorem cell11_arrivals :
    iter 171 7566946066 = 1 ∧ iter 144 68102514593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7566946066 ↔ P 68102514593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7566946066 ≠ iter k 68102514593 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3207: u = 7331 + 3207*8192 = 26279075, B = 15136747282, arrivals 145/121. -/
theorem cell12_arrivals :
    iter 145 15136747282 = 1 ∧ iter 121 136230725537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15136747282 ↔ P 136230725537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 144, value 2. -/
theorem cell12_meet : iter 144 15136747282 = iter 144 136230725537 := by
  decide +kernel
/-- Cell 13 at j = 3207: u = 3235 + 3207*16384 = 52546723, B = 30266912530, arrivals 122/122. -/
theorem cell13_arrivals :
    iter 122 30266912530 = 1 ∧ iter 122 272402212769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30266912530 ↔ P 272402212769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 41, value 15997133. -/
theorem cell13_meet : iter 41 30266912530 = iter 41 272402212769 := by
  decide +kernel
/-- Cell 14 at j = 3207: u = 11427 + 3207*32768 = 105098403, B = 60536680210, arrivals 212/212. -/
theorem cell14_arrivals :
    iter 212 60536680210 = 1 ∧ iter 212 544830121889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60536680210 ↔ P 544830121889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 61, value 5405384. -/
theorem cell14_meet : iter 61 60536680210 = iter 61 544830121889 := by
  decide +kernel
/-- Cell 16 at j = 3207: u = 27811 + 3207*131072 = 420375715, B = 242136411922, arrivals 176/176. -/
theorem cell16_arrivals :
    iter 176 242136411922 = 1 ∧ iter 176 2179227707297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242136411922 ↔ P 2179227707297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 539296751. -/
theorem cell16_meet : iter 31 242136411922 = iter 31 2179227707297 := by
  decide +kernel
/-- Cell 17 at j = 3207: u = 224419 + 3207*262144 = 840920227, B = 484370050834, arrivals 215/126. -/
theorem cell17_arrivals :
    iter 215 484370050834 = 1 ∧ iter 126 4359330457505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484370050834 ↔ P 4359330457505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 484370050834 ≠ iter k 4359330457505 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3207: u = 93347 + 3207*524288 = 1681484963, B = 968535338770, arrivals 143/216. -/
theorem cell18_arrivals :
    iter 143 968535338770 = 1 ∧ iter 216 8716818048929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 968535338770 ↔ P 8716818048929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 968535338770 ≠ iter k 8716818048929 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3207: u = 409824419 + 3207*452984832 = 1453132180643, B = 837004136050450, arrivals 221/232. -/
theorem cell28_arrivals :
    iter 221 837004136050450 = 1 ∧ iter 232 7533037224454049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 837004136050450 ↔ P 7533037224454049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 837004136050450 ≠ iter k 7533037224454049 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3207: [0, 1, 2, 9, 10, 11, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3694546 ≠ iter k 33250913 ∧
    iter k 7389586 ≠ iter k 66506273 ∧
    iter k 14781970 ≠ iter k 133037729 ∧
    iter k 1891954450 ≠ iter k 17027590049 ∧
    iter k 3783225106 ≠ iter k 34049025953 ∧
    iter k 7566946066 ≠ iter k 68102514593 ∧
    iter k 484370050834 ≠ iter k 4359330457505 ∧
    iter k 968535338770 ≠ iter k 8716818048929 ∧
    iter k 837004136050450 ≠ iter k 7533037224454049 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3207

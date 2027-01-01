set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3603.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3603, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3603 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3603.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3603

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










/-- Cell 0 at j = 3603: u = 0 + 3603*2 = 7206, B = 4150738, arrivals 130/130. -/
theorem cell0_arrivals :
    iter 130 4150738 = 1 ∧ iter 130 37356641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4150738 ↔ P 37356641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 64, value 47. -/
theorem cell0_meet : iter 64 4150738 = iter 64 37356641 := by
  decide +kernel
/-- Cell 1 at j = 3603: u = 1 + 3603*4 = 14413, B = 8301970, arrivals 112/139. -/
theorem cell1_arrivals :
    iter 112 8301970 = 1 ∧ iter 139 74717729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8301970 ↔ P 74717729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8301970 ≠ iter k 74717729 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3603: u = 7 + 3603*8 = 28831, B = 16606738, arrivals 132/159. -/
theorem cell2_arrivals :
    iter 132 16606738 = 1 ∧ iter 159 149460641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16606738 ↔ P 149460641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16606738 ≠ iter k 149460641 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3603: u = 11 + 3603*16 = 57659, B = 33211666, arrivals 87/152. -/
theorem cell3_arrivals :
    iter 87 33211666 = 1 ∧ iter 152 298904993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33211666 ↔ P 298904993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33211666 ≠ iter k 298904993 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3603: u = 19 + 3603*32 = 115315, B = 66421522, arrivals 96/134. -/
theorem cell4_arrivals :
    iter 96 66421522 = 1 ∧ iter 134 597793697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66421522 ↔ P 597793697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 66421522 = iter 133 597793697 := by
  decide +kernel
/-- Cell 5 at j = 3603: u = 3 + 3603*64 = 230595, B = 132822802, arrivals 311/311. -/
theorem cell5_arrivals :
    iter 311 132822802 = 1 ∧ iter 311 1195405217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132822802 ↔ P 1195405217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 44, value 19191350. -/
theorem cell5_meet : iter 44 132822802 = iter 44 1195405217 := by
  decide +kernel
/-- Cell 6 at j = 3603: u = 99 + 3603*128 = 461283, B = 265699090, arrivals 90/90. -/
theorem cell6_arrivals :
    iter 90 265699090 = 1 ∧ iter 90 2391291809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265699090 ↔ P 2391291809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 1497935. -/
theorem cell6_meet : iter 36 265699090 = iter 36 2391291809 := by
  decide +kernel
/-- Cell 7 at j = 3603: u = 35 + 3603*256 = 922403, B = 531304210, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 531304210 = 1 ∧ iter 145 4781737889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531304210 ↔ P 4781737889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 179517647. -/
theorem cell7_meet : iter 19 531304210 = iter 19 4781737889 := by
  decide +kernel
/-- Cell 8 at j = 3603: u = 419 + 3603*512 = 1845155, B = 1062809362, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 1062809362 = 1 ∧ iter 157 9565284257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1062809362 ↔ P 9565284257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 55, value 24995. -/
theorem cell8_meet : iter 55 1062809362 = iter 55 9565284257 := by
  decide +kernel
/-- Cell 9 at j = 3603: u = 675 + 3603*1024 = 3690147, B = 2125524754, arrivals 139/115. -/
theorem cell9_arrivals :
    iter 139 2125524754 = 1 ∧ iter 115 19129722785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2125524754 ↔ P 19129722785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 138, value 2. -/
theorem cell9_meet : iter 138 2125524754 = iter 138 19129722785 := by
  decide +kernel
/-- Cell 10 at j = 3603: u = 163 + 3603*2048 = 7379107, B = 4250365714, arrivals 140/262. -/
theorem cell10_arrivals :
    iter 140 4250365714 = 1 ∧ iter 262 38253291425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4250365714 ↔ P 38253291425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 261, value 2. -/
theorem cell10_meet : iter 261 4250365714 = iter 261 38253291425 := by
  decide +kernel
/-- Cell 11 at j = 3603: u = 1187 + 3603*4096 = 14759075, B = 8501227282, arrivals 198/117. -/
theorem cell11_arrivals :
    iter 198 8501227282 = 1 ∧ iter 117 76511045537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8501227282 ↔ P 76511045537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8501227282 ≠ iter k 76511045537 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3603: u = 7331 + 3603*8192 = 29523107, B = 17005309714, arrivals 161/169. -/
theorem cell12_arrivals :
    iter 161 17005309714 = 1 ∧ iter 169 153047787425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17005309714 ↔ P 153047787425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 168, value 2. -/
theorem cell12_meet : iter 168 17005309714 = iter 168 153047787425 := by
  decide +kernel
/-- Cell 13 at j = 3603: u = 3235 + 3603*16384 = 59034787, B = 34004037394, arrivals 151/119. -/
theorem cell13_arrivals :
    iter 151 34004037394 = 1 ∧ iter 119 306036336545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34004037394 ↔ P 306036336545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 150, value 2. -/
theorem cell13_meet : iter 150 34004037394 = iter 150 306036336545 := by
  decide +kernel
/-- Cell 14 at j = 3603: u = 11427 + 3603*32768 = 118074531, B = 68010929938, arrivals 120/120. -/
theorem cell14_arrivals :
    iter 120 68010929938 = 1 ∧ iter 120 612098369441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68010929938 ↔ P 612098369441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 104, value 803. -/
theorem cell14_meet : iter 104 68010929938 = iter 104 612098369441 := by
  decide +kernel
/-- Cell 16 at j = 3603: u = 27811 + 3603*131072 = 472280227, B = 272033410834, arrivals 122/146. -/
theorem cell16_arrivals :
    iter 122 272033410834 = 1 ∧ iter 146 2448300697505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272033410834 ↔ P 2448300697505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 145, value 2. -/
theorem cell16_meet : iter 145 272033410834 = iter 145 2448300697505 := by
  decide +kernel
/-- Cell 17 at j = 3603: u = 224419 + 3603*262144 = 944729251, B = 544164048658, arrivals 193/239. -/
theorem cell17_arrivals :
    iter 193 544164048658 = 1 ∧ iter 239 4897476437921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544164048658 ↔ P 4897476437921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 544164048658 = iter 238 4897476437921 := by
  decide +kernel
/-- Cell 18 at j = 3603: u = 93347 + 3603*524288 = 1889103011, B = 1088123334418, arrivals 110/324. -/
theorem cell18_arrivals :
    iter 110 1088123334418 = 1 ∧ iter 324 9793110009761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1088123334418 ↔ P 9793110009761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 323, value 2. -/
theorem cell18_meet : iter 323 1088123334418 = iter 323 9793110009761 := by
  decide +kernel
/-- Cell 28 at j = 3603: u = 409824419 + 3603*452984832 = 1632514174115, B = 940328164290322, arrivals 180/164. -/
theorem cell28_arrivals :
    iter 180 940328164290322 = 1 ∧ iter 164 8462953478612897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 940328164290322 ↔ P 8462953478612897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 179, value 2. -/
theorem cell28_meet : iter 179 940328164290322 = iter 179 8462953478612897 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3603: [1, 2, 3, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8301970 ≠ iter k 74717729 ∧
    iter k 16606738 ≠ iter k 149460641 ∧
    iter k 33211666 ≠ iter k 298904993 ∧
    iter k 8501227282 ≠ iter k 76511045537 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ3603

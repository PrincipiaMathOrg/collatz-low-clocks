set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3260.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3260, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3260 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3260.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3260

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










/-- Cell 0 at j = 3260: u = 0 + 3260*2 = 6520, B = 3755602, arrivals 106/160. -/
theorem cell0_arrivals :
    iter 106 3755602 = 1 ∧ iter 160 33800417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3755602 ↔ P 33800417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 3755602 = iter 159 33800417 := by
  decide +kernel
/-- Cell 1 at j = 3260: u = 1 + 3260*4 = 13041, B = 7511698, arrivals 115/123. -/
theorem cell1_arrivals :
    iter 115 7511698 = 1 ∧ iter 123 67605281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7511698 ↔ P 67605281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 122, value 2. -/
theorem cell1_meet : iter 122 7511698 = iter 122 67605281 := by
  decide +kernel
/-- Cell 2 at j = 3260: u = 7 + 3260*8 = 26087, B = 15026194, arrivals 124/116. -/
theorem cell2_arrivals :
    iter 124 15026194 = 1 ∧ iter 116 135235745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15026194 ↔ P 135235745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 15026194 = iter 123 135235745 := by
  decide +kernel
/-- Cell 3 at j = 3260: u = 11 + 3260*16 = 52171, B = 30050578, arrivals 125/144. -/
theorem cell3_arrivals :
    iter 125 30050578 = 1 ∧ iter 144 270455201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30050578 ↔ P 270455201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30050578 ≠ iter k 270455201 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3260: u = 19 + 3260*32 = 104339, B = 60099346, arrivals 64/145. -/
theorem cell4_arrivals :
    iter 64 60099346 = 1 ∧ iter 145 540894113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60099346 ↔ P 540894113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 60099346 ≠ iter k 540894113 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3260: u = 3 + 3260*64 = 208643, B = 120178450, arrivals 127/127. -/
theorem cell5_arrivals :
    iter 127 120178450 = 1 ∧ iter 127 1081606049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120178450 ↔ P 1081606049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 7227002. -/
theorem cell5_meet : iter 31 120178450 = iter 31 1081606049 := by
  decide +kernel
/-- Cell 6 at j = 3260: u = 99 + 3260*128 = 417379, B = 240410386, arrivals 128/128. -/
theorem cell6_arrivals :
    iter 128 240410386 = 1 ∧ iter 128 2163693473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240410386 ↔ P 2163693473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 10153766. -/
theorem cell6_meet : iter 22 240410386 = iter 22 2163693473 := by
  decide +kernel
/-- Cell 7 at j = 3260: u = 35 + 3260*256 = 834595, B = 480726802, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 480726802 = 1 ∧ iter 113 4326541217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480726802 ↔ P 4326541217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 48126962. -/
theorem cell7_meet : iter 16 480726802 = iter 16 4326541217 := by
  decide +kernel
/-- Cell 8 at j = 3260: u = 419 + 3260*512 = 1669539, B = 961654546, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 961654546 = 1 ∧ iter 130 8654890913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 961654546 ↔ P 8654890913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 15230855. -/
theorem cell8_meet : iter 25 961654546 = iter 25 8654890913 := by
  decide +kernel
/-- Cell 9 at j = 3260: u = 675 + 3260*1024 = 3338915, B = 1923215122, arrivals 188/153. -/
theorem cell9_arrivals :
    iter 188 1923215122 = 1 ∧ iter 153 17308936097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1923215122 ↔ P 17308936097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1923215122 ≠ iter k 17308936097 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3260: u = 163 + 3260*2048 = 6676643, B = 3845746450, arrivals 116/132. -/
theorem cell10_arrivals :
    iter 116 3845746450 = 1 ∧ iter 132 34611718049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3845746450 ↔ P 34611718049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 131, value 2. -/
theorem cell10_meet : iter 131 3845746450 = iter 131 34611718049 := by
  decide +kernel
/-- Cell 11 at j = 3260: u = 1187 + 3260*4096 = 13354147, B = 7691988754, arrivals 101/133. -/
theorem cell11_arrivals :
    iter 101 7691988754 = 1 ∧ iter 133 69227898785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7691988754 ↔ P 69227898785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 132, value 2. -/
theorem cell11_meet : iter 132 7691988754 = iter 132 69227898785 := by
  decide +kernel
/-- Cell 12 at j = 3260: u = 7331 + 3260*8192 = 26713251, B = 15386832658, arrivals 134/134. -/
theorem cell12_arrivals :
    iter 134 15386832658 = 1 ∧ iter 134 138481493921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15386832658 ↔ P 138481493921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 110, value 692. -/
theorem cell12_meet : iter 110 15386832658 = iter 110 138481493921 := by
  decide +kernel
/-- Cell 13 at j = 3260: u = 3235 + 3260*16384 = 53415075, B = 30767083282, arrivals 200/200. -/
theorem cell13_arrivals :
    iter 200 30767083282 = 1 ∧ iter 200 276903749537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30767083282 ↔ P 276903749537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 62, value 333787841. -/
theorem cell13_meet : iter 62 30767083282 = iter 62 276903749537 := by
  decide +kernel
/-- Cell 14 at j = 3260: u = 11427 + 3260*32768 = 106835107, B = 61537021714, arrivals 120/120. -/
theorem cell14_arrivals :
    iter 120 61537021714 = 1 ∧ iter 120 553833195425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61537021714 ↔ P 553833195425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 30, value 274115864. -/
theorem cell14_meet : iter 30 61537021714 = iter 30 553833195425 := by
  decide +kernel
/-- Cell 16 at j = 3260: u = 27811 + 3260*131072 = 427322531, B = 246137777938, arrivals 203/203. -/
theorem cell16_arrivals :
    iter 203 246137777938 = 1 ∧ iter 203 2215240001441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246137777938 ↔ P 2215240001441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 548208767. -/
theorem cell16_meet : iter 31 246137777938 = iter 31 2215240001441 := by
  decide +kernel
/-- Cell 17 at j = 3260: u = 224419 + 3260*262144 = 854813859, B = 492372782866, arrivals 77/107. -/
theorem cell17_arrivals :
    iter 77 492372782866 = 1 ∧ iter 107 4431355045793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492372782866 ↔ P 4431355045793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 106, value 2. -/
theorem cell17_meet : iter 106 492372782866 = iter 106 4431355045793 := by
  decide +kernel
/-- Cell 18 at j = 3260: u = 93347 + 3260*524288 = 1709272227, B = 984540802834, arrivals 108/178. -/
theorem cell18_arrivals :
    iter 108 984540802834 = 1 ∧ iter 178 8860867225505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 984540802834 ↔ P 8860867225505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 177, value 2. -/
theorem cell18_meet : iter 177 984540802834 = iter 177 8860867225505 := by
  decide +kernel
/-- Cell 28 at j = 3260: u = 409824419 + 3260*452984832 = 1477140376739, B = 850832857001746, arrivals 183/267. -/
theorem cell28_arrivals :
    iter 183 850832857001746 = 1 ∧ iter 267 7657495713015713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 850832857001746 ↔ P 7657495713015713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 266, value 2. -/
theorem cell28_meet : iter 266 850832857001746 = iter 266 7657495713015713 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3260: [3, 4, 9]. -/
theorem never_meet_cells (k : Nat) :
    iter k 30050578 ≠ iter k 270455201 ∧
    iter k 60099346 ≠ iter k 540894113 ∧
    iter k 1923215122 ≠ iter k 17308936097 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell9_never_meet k⟩

end GuardedOutstandingJ3260

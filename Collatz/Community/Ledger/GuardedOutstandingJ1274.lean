set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1274.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1274, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1274 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1274.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1274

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










/-- Cell 0 at j = 1274: u = 0 + 1274*2 = 2548, B = 1467730, arrivals 203/100. -/
theorem cell0_arrivals :
    iter 203 1467730 = 1 ∧ iter 100 13209569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1467730 ↔ P 13209569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1467730 ≠ iter k 13209569 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1274: u = 1 + 1274*4 = 5097, B = 2935954, arrivals 101/101. -/
theorem cell1_arrivals :
    iter 101 2935954 = 1 ∧ iter 101 26423585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2935954 ↔ P 26423585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 21, value 744005. -/
theorem cell1_meet : iter 21 2935954 = iter 21 26423585 := by
  decide +kernel
/-- Cell 2 at j = 1274: u = 7 + 1274*8 = 10199, B = 5874706, arrivals 140/102. -/
theorem cell2_arrivals :
    iter 140 5874706 = 1 ∧ iter 102 52872353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5874706 ↔ P 52872353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 5874706 = iter 139 52872353 := by
  decide +kernel
/-- Cell 3 at j = 1274: u = 11 + 1274*16 = 20395, B = 11747602, arrivals 65/103. -/
theorem cell3_arrivals :
    iter 65 11747602 = 1 ∧ iter 103 105728417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11747602 ↔ P 105728417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 102, value 2. -/
theorem cell3_meet : iter 102 11747602 = iter 102 105728417 := by
  decide +kernel
/-- Cell 4 at j = 1274: u = 19 + 1274*32 = 40787, B = 23493394, arrivals 161/104. -/
theorem cell4_arrivals :
    iter 161 23493394 = 1 ∧ iter 104 211440545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23493394 ↔ P 211440545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 23493394 ≠ iter k 211440545 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1274: u = 3 + 1274*64 = 81539, B = 46966546, arrivals 135/208. -/
theorem cell5_arrivals :
    iter 135 46966546 = 1 ∧ iter 208 422698913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46966546 ↔ P 422698913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 46966546 ≠ iter k 422698913 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1274: u = 99 + 1274*128 = 163171, B = 93986578, arrivals 117/125. -/
theorem cell6_arrivals :
    iter 117 93986578 = 1 ∧ iter 125 845879201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93986578 ↔ P 845879201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 124, value 2. -/
theorem cell6_meet : iter 124 93986578 = iter 124 845879201 := by
  decide +kernel
/-- Cell 7 at j = 1274: u = 35 + 1274*256 = 326179, B = 187879186, arrivals 118/107. -/
theorem cell7_arrivals :
    iter 118 187879186 = 1 ∧ iter 107 1690912673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187879186 ↔ P 1690912673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 187879186 ≠ iter k 1690912673 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1274: u = 419 + 1274*512 = 652707, B = 375959314, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 375959314 = 1 ∧ iter 135 3383633825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375959314 ↔ P 3383633825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 142908239. -/
theorem cell8_meet : iter 22 375959314 = iter 22 3383633825 := by
  decide +kernel
/-- Cell 9 at j = 1274: u = 675 + 1274*1024 = 1305251, B = 751824658, arrivals 109/269. -/
theorem cell9_arrivals :
    iter 109 751824658 = 1 ∧ iter 269 6766421921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 751824658 ↔ P 6766421921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 268, value 2. -/
theorem cell9_meet : iter 268 751824658 = iter 268 6766421921 := by
  decide +kernel
/-- Cell 10 at j = 1274: u = 163 + 1274*2048 = 2609315, B = 1502965522, arrivals 121/110. -/
theorem cell10_arrivals :
    iter 121 1502965522 = 1 ∧ iter 110 13526689697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1502965522 ↔ P 13526689697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1502965522 ≠ iter k 13526689697 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1274: u = 1187 + 1274*4096 = 5219491, B = 3006426898, arrivals 214/214. -/
theorem cell11_arrivals :
    iter 214 3006426898 = 1 ∧ iter 214 27057842081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3006426898 ↔ P 27057842081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 135594911. -/
theorem cell11_meet : iter 33 3006426898 = iter 33 27057842081 := by
  decide +kernel
/-- Cell 12 at j = 1274: u = 7331 + 1274*8192 = 10443939, B = 6015708946, arrivals 161/112. -/
theorem cell12_arrivals :
    iter 161 6015708946 = 1 ∧ iter 112 54141380513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6015708946 ↔ P 54141380513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6015708946 ≠ iter k 54141380513 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1274: u = 3235 + 1274*16384 = 20876451, B = 12024835858, arrivals 143/143. -/
theorem cell13_arrivals :
    iter 143 12024835858 = 1 ∧ iter 143 108223522721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12024835858 ↔ P 108223522721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 120, value 1154. -/
theorem cell13_meet : iter 120 12024835858 = iter 120 108223522721 := by
  decide +kernel
/-- Cell 14 at j = 1274: u = 11427 + 1274*32768 = 41757859, B = 24052526866, arrivals 217/128. -/
theorem cell14_arrivals :
    iter 217 24052526866 = 1 ∧ iter 128 216472741793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24052526866 ↔ P 216472741793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 24052526866 ≠ iter k 216472741793 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1274: u = 27811 + 1274*131072 = 167013539, B = 96199798546, arrivals 146/165. -/
theorem cell16_arrivals :
    iter 146 96199798546 = 1 ∧ iter 165 865798186913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96199798546 ↔ P 865798186913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 96199798546 ≠ iter k 865798186913 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1274: u = 224419 + 1274*262144 = 334195875, B = 192496824082, arrivals 117/117. -/
theorem cell17_arrivals :
    iter 117 192496824082 = 1 ∧ iter 117 1732471416737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192496824082 ↔ P 1732471416737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 78, value 95600. -/
theorem cell17_meet : iter 78 192496824082 = iter 78 1732471416737 := by
  decide +kernel
/-- Cell 18 at j = 1274: u = 93347 + 1274*524288 = 668036259, B = 384788885266, arrivals 148/148. -/
theorem cell18_arrivals :
    iter 148 384788885266 = 1 ∧ iter 148 3463099967393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384788885266 ↔ P 3463099967393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 43, value 50843630. -/
theorem cell18_meet : iter 43 384788885266 = iter 43 3463099967393 := by
  decide +kernel
/-- Cell 28 at j = 1274: u = 409824419 + 1274*452984832 = 577512500387, B = 332647200222994, arrivals 169/207. -/
theorem cell28_arrivals :
    iter 169 332647200222994 = 1 ∧ iter 207 2993824802006945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332647200222994 ↔ P 2993824802006945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 206, value 2. -/
theorem cell28_meet : iter 206 332647200222994 = iter 206 2993824802006945 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1274: [0, 4, 5, 7, 10, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1467730 ≠ iter k 13209569 ∧
    iter k 23493394 ≠ iter k 211440545 ∧
    iter k 46966546 ≠ iter k 422698913 ∧
    iter k 187879186 ≠ iter k 1690912673 ∧
    iter k 1502965522 ≠ iter k 13526689697 ∧
    iter k 6015708946 ≠ iter k 54141380513 ∧
    iter k 24052526866 ≠ iter k 216472741793 ∧
    iter k 96199798546 ≠ iter k 865798186913 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1274

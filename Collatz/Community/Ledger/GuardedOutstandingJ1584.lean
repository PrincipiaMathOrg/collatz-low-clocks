set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1584.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1584, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1584 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1584.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1584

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










/-- Cell 0 at j = 1584: u = 0 + 1584*2 = 3168, B = 1824850, arrivals 151/94. -/
theorem cell0_arrivals :
    iter 151 1824850 = 1 ∧ iter 94 16423649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1824850 ↔ P 16423649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1824850 ≠ iter k 16423649 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1584: u = 1 + 1584*4 = 6337, B = 3650194, arrivals 76/171. -/
theorem cell1_arrivals :
    iter 76 3650194 = 1 ∧ iter 171 32851745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3650194 ↔ P 32851745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3650194 ≠ iter k 32851745 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1584: u = 7 + 1584*8 = 12679, B = 7303186, arrivals 115/129. -/
theorem cell2_arrivals :
    iter 115 7303186 = 1 ∧ iter 129 65728673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7303186 ↔ P 65728673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 128, value 2. -/
theorem cell2_meet : iter 128 7303186 = iter 128 65728673 := by
  decide +kernel
/-- Cell 3 at j = 1584: u = 11 + 1584*16 = 25355, B = 14604562, arrivals 116/97. -/
theorem cell3_arrivals :
    iter 116 14604562 = 1 ∧ iter 97 131441057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14604562 ↔ P 131441057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14604562 ≠ iter k 131441057 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1584: u = 19 + 1584*32 = 50707, B = 29207314, arrivals 220/220. -/
theorem cell4_arrivals :
    iter 220 29207314 = 1 ∧ iter 220 262865825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29207314 ↔ P 262865825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 48, value 791273. -/
theorem cell4_meet : iter 48 29207314 = iter 48 262865825 := by
  decide +kernel
/-- Cell 5 at j = 1584: u = 3 + 1584*64 = 101379, B = 58394386, arrivals 156/156. -/
theorem cell5_arrivals :
    iter 156 58394386 = 1 ∧ iter 156 525549473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58394386 ↔ P 525549473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 3699443. -/
theorem cell5_meet : iter 23 58394386 = iter 23 525549473 := by
  decide +kernel
/-- Cell 6 at j = 1584: u = 99 + 1584*128 = 202851, B = 116842258, arrivals 81/81. -/
theorem cell6_arrivals :
    iter 81 116842258 = 1 ∧ iter 81 1051580321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116842258 ↔ P 1051580321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 45, value 104213. -/
theorem cell6_meet : iter 45 116842258 = iter 45 1051580321 := by
  decide +kernel
/-- Cell 7 at j = 1584: u = 35 + 1584*256 = 405539, B = 233590546, arrivals 150/150. -/
theorem cell7_arrivals :
    iter 150 233590546 = 1 ∧ iter 150 2102314913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233590546 ↔ P 2102314913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 23385431. -/
theorem cell7_meet : iter 16 233590546 = iter 16 2102314913 := by
  decide +kernel
/-- Cell 8 at j = 1584: u = 419 + 1584*512 = 811427, B = 467382034, arrivals 121/121. -/
theorem cell8_arrivals :
    iter 121 467382034 = 1 ∧ iter 121 4206438305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467382034 ↔ P 4206438305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 35093234. -/
theorem cell8_meet : iter 18 467382034 = iter 18 4206438305 := by
  decide +kernel
/-- Cell 9 at j = 1584: u = 675 + 1584*1024 = 1622691, B = 934670098, arrivals 122/271. -/
theorem cell9_arrivals :
    iter 122 934670098 = 1 ∧ iter 271 8412030881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 934670098 ↔ P 8412030881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 934670098 ≠ iter k 8412030881 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1584: u = 163 + 1584*2048 = 3244195, B = 1868656402, arrivals 69/123. -/
theorem cell10_arrivals :
    iter 69 1868656402 = 1 ∧ iter 123 16817907617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1868656402 ↔ P 16817907617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 122, value 2. -/
theorem cell10_meet : iter 122 1868656402 = iter 122 16817907617 := by
  decide +kernel
/-- Cell 11 at j = 1584: u = 1187 + 1584*4096 = 6489251, B = 3737808658, arrivals 162/181. -/
theorem cell11_arrivals :
    iter 162 3737808658 = 1 ∧ iter 181 33640277921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3737808658 ↔ P 33640277921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3737808658 ≠ iter k 33640277921 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1584: u = 7331 + 1584*8192 = 12983459, B = 7478472466, arrivals 228/171. -/
theorem cell12_arrivals :
    iter 228 7478472466 = 1 ∧ iter 171 67306252193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7478472466 ↔ P 67306252193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7478472466 ≠ iter k 67306252193 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1584: u = 3235 + 1584*16384 = 25955491, B = 14950362898, arrivals 126/126. -/
theorem cell13_arrivals :
    iter 126 14950362898 = 1 ∧ iter 126 134553266081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14950362898 ↔ P 134553266081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 116, value 11. -/
theorem cell13_meet : iter 116 14950362898 = iter 116 134553266081 := by
  decide +kernel
/-- Cell 14 at j = 1584: u = 11427 + 1584*32768 = 51915939, B = 29903580946, arrivals 127/184. -/
theorem cell14_arrivals :
    iter 127 29903580946 = 1 ∧ iter 184 269132228513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29903580946 ↔ P 269132228513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 29903580946 ≠ iter k 269132228513 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1584: u = 27811 + 1584*131072 = 207645859, B = 119604014866, arrivals 129/159. -/
theorem cell16_arrivals :
    iter 129 119604014866 = 1 ∧ iter 159 1076436133793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119604014866 ↔ P 1076436133793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 158, value 2. -/
theorem cell16_meet : iter 158 119604014866 = iter 158 1076436133793 := by
  decide +kernel
/-- Cell 17 at j = 1584: u = 224419 + 1584*262144 = 415460515, B = 239305256722, arrivals 233/233. -/
theorem cell17_arrivals :
    iter 233 239305256722 = 1 ∧ iter 233 2153747310497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239305256722 ↔ P 2153747310497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 227, value 20. -/
theorem cell17_meet : iter 227 239305256722 = iter 227 2153747310497 := by
  decide +kernel
/-- Cell 18 at j = 1584: u = 93347 + 1584*524288 = 830565539, B = 478405750546, arrivals 169/196. -/
theorem cell18_arrivals :
    iter 169 478405750546 = 1 ∧ iter 196 4305651754913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478405750546 ↔ P 4305651754913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 478405750546 ≠ iter k 4305651754913 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1584: u = 409824419 + 1584*452984832 = 717937798307, B = 413532171824914, arrivals 247/150. -/
theorem cell28_arrivals :
    iter 247 413532171824914 = 1 ∧ iter 150 3721789546424225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413532171824914 ↔ P 3721789546424225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 413532171824914 ≠ iter k 3721789546424225 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1584: [0, 1, 3, 9, 11, 12, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1824850 ≠ iter k 16423649 ∧
    iter k 3650194 ≠ iter k 32851745 ∧
    iter k 14604562 ≠ iter k 131441057 ∧
    iter k 934670098 ≠ iter k 8412030881 ∧
    iter k 3737808658 ≠ iter k 33640277921 ∧
    iter k 7478472466 ≠ iter k 67306252193 ∧
    iter k 29903580946 ≠ iter k 269132228513 ∧
    iter k 478405750546 ≠ iter k 4305651754913 ∧
    iter k 413532171824914 ≠ iter k 3721789546424225 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1584

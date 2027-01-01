set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3511.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3511, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3511 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3511.  For the 14 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3511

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










/-- Cell 0 at j = 3511: u = 0 + 3511*2 = 7022, B = 4044754, arrivals 141/92. -/
theorem cell0_arrivals :
    iter 141 4044754 = 1 ∧ iter 92 36402785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4044754 ↔ P 36402785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4044754 ≠ iter k 36402785 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3511: u = 1 + 3511*4 = 14045, B = 8090002, arrivals 142/142. -/
theorem cell1_arrivals :
    iter 142 8090002 = 1 ∧ iter 142 72810017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8090002 ↔ P 72810017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 36, value 136829. -/
theorem cell1_meet : iter 36 8090002 = iter 36 72810017 := by
  decide +kernel
/-- Cell 2 at j = 3511: u = 7 + 3511*8 = 28095, B = 16182802, arrivals 105/78. -/
theorem cell2_arrivals :
    iter 105 16182802 = 1 ∧ iter 78 145645217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16182802 ↔ P 145645217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16182802 ≠ iter k 145645217 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3511: u = 11 + 3511*16 = 56187, B = 32363794, arrivals 95/182. -/
theorem cell3_arrivals :
    iter 95 32363794 = 1 ∧ iter 182 291274145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32363794 ↔ P 291274145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32363794 ≠ iter k 291274145 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3511: u = 19 + 3511*32 = 112371, B = 64725778, arrivals 96/237. -/
theorem cell4_arrivals :
    iter 96 64725778 = 1 ∧ iter 237 582532001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64725778 ↔ P 582532001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 64725778 ≠ iter k 582532001 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3511: u = 3 + 3511*64 = 224707, B = 129431314, arrivals 154/154. -/
theorem cell5_arrivals :
    iter 154 129431314 = 1 ∧ iter 154 1164881825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129431314 ↔ P 1164881825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 70, value 1829. -/
theorem cell5_meet : iter 70 129431314 = iter 70 1164881825 := by
  decide +kernel
/-- Cell 6 at j = 3511: u = 99 + 3511*128 = 449507, B = 258916114, arrivals 98/147. -/
theorem cell6_arrivals :
    iter 98 258916114 = 1 ∧ iter 147 2330245025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258916114 ↔ P 2330245025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 258916114 ≠ iter k 2330245025 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3511: u = 35 + 3511*256 = 898851, B = 517738258, arrivals 167/148. -/
theorem cell7_arrivals :
    iter 167 517738258 = 1 ∧ iter 148 4659644321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517738258 ↔ P 4659644321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 517738258 ≠ iter k 4659644321 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3511: u = 419 + 3511*512 = 1798051, B = 1035677458, arrivals 103/103. -/
theorem cell8_arrivals :
    iter 103 1035677458 = 1 ∧ iter 103 9321097121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1035677458 ↔ P 9321097121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 73814591. -/
theorem cell8_meet : iter 26 1035677458 = iter 26 9321097121 := by
  decide +kernel
/-- Cell 9 at j = 3511: u = 675 + 3511*1024 = 3595939, B = 2071260946, arrivals 101/196. -/
theorem cell9_arrivals :
    iter 101 2071260946 = 1 ∧ iter 196 18641348513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2071260946 ↔ P 18641348513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2071260946 ≠ iter k 18641348513 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3511: u = 163 + 3511*2048 = 7190691, B = 4141838098, arrivals 102/159. -/
theorem cell10_arrivals :
    iter 102 4141838098 = 1 ∧ iter 159 37276542881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4141838098 ↔ P 37276542881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4141838098 ≠ iter k 37276542881 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3511: u = 1187 + 3511*4096 = 14382243, B = 8284172050, arrivals 171/244. -/
theorem cell11_arrivals :
    iter 171 8284172050 = 1 ∧ iter 244 74557548449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8284172050 ↔ P 74557548449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8284172050 ≠ iter k 74557548449 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3511: u = 7331 + 3511*8192 = 28769443, B = 16571199250, arrivals 156/172. -/
theorem cell12_arrivals :
    iter 156 16571199250 = 1 ∧ iter 172 149140793249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16571199250 ↔ P 149140793249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 171, value 2. -/
theorem cell12_meet : iter 171 16571199250 = iter 171 149140793249 := by
  decide +kernel
/-- Cell 13 at j = 3511: u = 3235 + 3511*16384 = 57527459, B = 33135816466, arrivals 246/173. -/
theorem cell13_arrivals :
    iter 246 33135816466 = 1 ∧ iter 173 298222348193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33135816466 ↔ P 298222348193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33135816466 ≠ iter k 298222348193 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3511: u = 11427 + 3511*32768 = 115059875, B = 66274488082, arrivals 155/247. -/
theorem cell14_arrivals :
    iter 155 66274488082 = 1 ∧ iter 247 596470392737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66274488082 ↔ P 596470392737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 246, value 2. -/
theorem cell14_meet : iter 246 66274488082 = iter 246 596470392737 := by
  decide +kernel
/-- Cell 16 at j = 3511: u = 27811 + 3511*131072 = 460221603, B = 265087643410, arrivals 249/108. -/
theorem cell16_arrivals :
    iter 249 265087643410 = 1 ∧ iter 108 2385788790689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265087643410 ↔ P 2385788790689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 265087643410 ≠ iter k 2385788790689 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3511: u = 224419 + 3511*262144 = 920612003, B = 530272513810, arrivals 250/277. -/
theorem cell17_arrivals :
    iter 250 530272513810 = 1 ∧ iter 277 4772452624289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530272513810 ↔ P 4772452624289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 530272513810 ≠ iter k 4772452624289 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3511: u = 93347 + 3511*524288 = 1840868515, B = 1060340264722, arrivals 251/186. -/
theorem cell18_arrivals :
    iter 251 1060340264722 = 1 ∧ iter 186 9543062382497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1060340264722 ↔ P 9543062382497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1060340264722 ≠ iter k 9543062382497 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3511: u = 409824419 + 3511*452984832 = 1590839569571, B = 916323592072978, arrivals 256/251. -/
theorem cell28_arrivals :
    iter 256 916323592072978 = 1 ∧ iter 251 8246912328656801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 916323592072978 ↔ P 8246912328656801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 916323592072978 ≠ iter k 8246912328656801 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 14 opposite-parity cells at j = 3511: [0, 2, 3, 4, 6, 7, 9, 10, 11, 13, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4044754 ≠ iter k 36402785 ∧
    iter k 16182802 ≠ iter k 145645217 ∧
    iter k 32363794 ≠ iter k 291274145 ∧
    iter k 64725778 ≠ iter k 582532001 ∧
    iter k 258916114 ≠ iter k 2330245025 ∧
    iter k 517738258 ≠ iter k 4659644321 ∧
    iter k 2071260946 ≠ iter k 18641348513 ∧
    iter k 4141838098 ≠ iter k 37276542881 ∧
    iter k 8284172050 ≠ iter k 74557548449 ∧
    iter k 33135816466 ≠ iter k 298222348193 ∧
    iter k 265087643410 ≠ iter k 2385788790689 ∧
    iter k 530272513810 ≠ iter k 4772452624289 ∧
    iter k 1060340264722 ≠ iter k 9543062382497 ∧
    iter k 916323592072978 ≠ iter k 8246912328656801 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3511

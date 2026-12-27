set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1869.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1869, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1869 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1869.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1869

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










/-- Cell 0 at j = 1869: u = 0 + 1869*2 = 3738, B = 2153170, arrivals 118/72. -/
theorem cell0_arrivals :
    iter 118 2153170 = 1 ∧ iter 72 19378529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2153170 ↔ P 19378529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 117, value 2. -/
theorem cell0_meet : iter 117 2153170 = iter 117 19378529 := by
  decide +kernel
/-- Cell 1 at j = 1869: u = 1 + 1869*4 = 7477, B = 4306834, arrivals 111/165. -/
theorem cell1_arrivals :
    iter 111 4306834 = 1 ∧ iter 165 38761505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4306834 ↔ P 38761505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 164, value 2. -/
theorem cell1_meet : iter 164 4306834 = iter 164 38761505 := by
  decide +kernel
/-- Cell 2 at j = 1869: u = 7 + 1869*8 = 14959, B = 8616466, arrivals 139/223. -/
theorem cell2_arrivals :
    iter 139 8616466 = 1 ∧ iter 223 77548193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8616466 ↔ P 77548193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 222, value 2. -/
theorem cell2_meet : iter 222 8616466 = iter 222 77548193 := by
  decide +kernel
/-- Cell 3 at j = 1869: u = 11 + 1869*16 = 29915, B = 17231122, arrivals 113/102. -/
theorem cell3_arrivals :
    iter 113 17231122 = 1 ∧ iter 102 155080097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17231122 ↔ P 155080097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17231122 ≠ iter k 155080097 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1869: u = 19 + 1869*32 = 59827, B = 34460434, arrivals 122/152. -/
theorem cell4_arrivals :
    iter 122 34460434 = 1 ∧ iter 152 310143905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34460434 ↔ P 310143905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 151, value 2. -/
theorem cell4_meet : iter 151 34460434 = iter 151 310143905 := by
  decide +kernel
/-- Cell 5 at j = 1869: u = 3 + 1869*64 = 119619, B = 68900626, arrivals 199/161. -/
theorem cell5_arrivals :
    iter 199 68900626 = 1 ∧ iter 161 620105633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68900626 ↔ P 620105633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 198, value 2. -/
theorem cell5_meet : iter 198 68900626 = iter 198 620105633 := by
  decide +kernel
/-- Cell 6 at j = 1869: u = 99 + 1869*128 = 239331, B = 137854738, arrivals 162/162. -/
theorem cell6_arrivals :
    iter 162 137854738 = 1 ∧ iter 162 1240692641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137854738 ↔ P 1240692641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 106, value 24011. -/
theorem cell6_meet : iter 106 137854738 = iter 106 1240692641 := by
  decide +kernel
/-- Cell 7 at j = 1869: u = 35 + 1869*256 = 478499, B = 275615506, arrivals 201/79. -/
theorem cell7_arrivals :
    iter 201 275615506 = 1 ∧ iter 79 2480539553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275615506 ↔ P 2480539553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 200, value 2. -/
theorem cell7_meet : iter 200 275615506 = iter 200 2480539553 := by
  decide +kernel
/-- Cell 8 at j = 1869: u = 419 + 1869*512 = 957347, B = 551431954, arrivals 145/107. -/
theorem cell8_arrivals :
    iter 145 551431954 = 1 ∧ iter 107 4962887585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551431954 ↔ P 4962887585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 144, value 2. -/
theorem cell8_meet : iter 144 551431954 = iter 144 4962887585 := by
  decide +kernel
/-- Cell 9 at j = 1869: u = 675 + 1869*1024 = 1914531, B = 1102769938, arrivals 81/203. -/
theorem cell9_arrivals :
    iter 81 1102769938 = 1 ∧ iter 203 9924929441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1102769938 ↔ P 9924929441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 202, value 2. -/
theorem cell9_meet : iter 202 1102769938 = iter 202 9924929441 := by
  decide +kernel
/-- Cell 10 at j = 1869: u = 163 + 1869*2048 = 3827875, B = 2204856082, arrivals 120/139. -/
theorem cell10_arrivals :
    iter 120 2204856082 = 1 ∧ iter 139 19843704737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2204856082 ↔ P 19843704737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2204856082 ≠ iter k 19843704737 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1869: u = 1187 + 1869*4096 = 7656611, B = 4410208018, arrivals 102/270. -/
theorem cell11_arrivals :
    iter 102 4410208018 = 1 ∧ iter 270 39691872161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4410208018 ↔ P 39691872161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 269, value 2. -/
theorem cell11_meet : iter 269 4410208018 = iter 269 39691872161 := by
  decide +kernel
/-- Cell 12 at j = 1869: u = 7331 + 1869*8192 = 15318179, B = 8823271186, arrivals 233/149. -/
theorem cell12_arrivals :
    iter 233 8823271186 = 1 ∧ iter 149 79409440673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8823271186 ↔ P 79409440673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 232, value 2. -/
theorem cell12_meet : iter 232 8823271186 = iter 232 79409440673 := by
  decide +kernel
/-- Cell 13 at j = 1869: u = 3235 + 1869*16384 = 30624931, B = 17639960338, arrivals 169/169. -/
theorem cell13_arrivals :
    iter 169 17639960338 = 1 ∧ iter 169 158759643041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17639960338 ↔ P 158759643041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 68, value 36917. -/
theorem cell13_meet : iter 68 17639960338 = iter 68 158759643041 := by
  decide +kernel
/-- Cell 14 at j = 1869: u = 11427 + 1869*32768 = 61254819, B = 35282775826, arrivals 132/124. -/
theorem cell14_arrivals :
    iter 132 35282775826 = 1 ∧ iter 124 317544982433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35282775826 ↔ P 317544982433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 131, value 2. -/
theorem cell14_meet : iter 131 35282775826 = iter 131 317544982433 := by
  decide +kernel
/-- Cell 16 at j = 1869: u = 27811 + 1869*131072 = 245001379, B = 141120794386, arrivals 172/153. -/
theorem cell16_arrivals :
    iter 172 141120794386 = 1 ∧ iter 153 1270087149473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141120794386 ↔ P 1270087149473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 141120794386 ≠ iter k 1270087149473 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1869: u = 224419 + 1869*262144 = 490171555, B = 282338815762, arrivals 173/173. -/
theorem cell17_arrivals :
    iter 173 282338815762 = 1 ∧ iter 173 2541049341857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282338815762 ↔ P 2541049341857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 108, value 1365977. -/
theorem cell17_meet : iter 108 282338815762 = iter 108 2541049341857 := by
  decide +kernel
/-- Cell 18 at j = 1869: u = 93347 + 1869*524288 = 979987619, B = 564472868626, arrivals 90/185. -/
theorem cell18_arrivals :
    iter 90 564472868626 = 1 ∧ iter 185 5080255817633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564472868626 ↔ P 5080255817633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 564472868626 ≠ iter k 5080255817633 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1869: u = 409824419 + 1869*452984832 = 847038475427, B = 487894161846034, arrivals 133/244. -/
theorem cell28_arrivals :
    iter 133 487894161846034 = 1 ∧ iter 244 4391047456614305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487894161846034 ↔ P 4391047456614305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 487894161846034 ≠ iter k 4391047456614305 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1869: [3, 10, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17231122 ≠ iter k 155080097 ∧
    iter k 2204856082 ≠ iter k 19843704737 ∧
    iter k 141120794386 ≠ iter k 1270087149473 ∧
    iter k 564472868626 ≠ iter k 5080255817633 ∧
    iter k 487894161846034 ≠ iter k 4391047456614305 :=
  ⟨cell3_never_meet k, cell10_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1869

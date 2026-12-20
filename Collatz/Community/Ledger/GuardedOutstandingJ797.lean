set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 797.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 797, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 797 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 797.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ797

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










/-- Cell 0 at j = 797: u = 0 + 797*2 = 1594, B = 918226, arrivals 47/112. -/
theorem cell0_arrivals :
    iter 47 918226 = 1 ∧ iter 112 8264033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 918226 ↔ P 8264033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 918226 ≠ iter k 8264033 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 797: u = 1 + 797*4 = 3189, B = 1836946, arrivals 132/216. -/
theorem cell1_arrivals :
    iter 132 1836946 = 1 ∧ iter 216 16532513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1836946 ↔ P 16532513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 215, value 2. -/
theorem cell1_meet : iter 215 1836946 = iter 215 16532513 := by
  decide +kernel
/-- Cell 2 at j = 797: u = 7 + 797*8 = 6383, B = 3676690, arrivals 114/160. -/
theorem cell2_arrivals :
    iter 114 3676690 = 1 ∧ iter 160 33090209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3676690 ↔ P 33090209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 159, value 2. -/
theorem cell2_meet : iter 159 3676690 = iter 159 33090209 := by
  decide +kernel
/-- Cell 3 at j = 797: u = 11 + 797*16 = 12763, B = 7351570, arrivals 142/115. -/
theorem cell3_arrivals :
    iter 142 7351570 = 1 ∧ iter 115 66164129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7351570 ↔ P 66164129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7351570 ≠ iter k 66164129 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 797: u = 19 + 797*32 = 25523, B = 14701330, arrivals 78/127. -/
theorem cell4_arrivals :
    iter 78 14701330 = 1 ∧ iter 127 132311969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14701330 ↔ P 132311969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 14701330 ≠ iter k 132311969 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 797: u = 3 + 797*64 = 51011, B = 29382418, arrivals 144/144. -/
theorem cell5_arrivals :
    iter 144 29382418 = 1 ∧ iter 144 264441761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29382418 ↔ P 264441761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 43, value 943427. -/
theorem cell5_meet : iter 43 29382418 = iter 43 264441761 := by
  decide +kernel
/-- Cell 6 at j = 797: u = 99 + 797*128 = 102115, B = 58818322, arrivals 118/145. -/
theorem cell6_arrivals :
    iter 118 58818322 = 1 ∧ iter 145 529364897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58818322 ↔ P 529364897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 58818322 ≠ iter k 529364897 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 797: u = 35 + 797*256 = 204067, B = 117542674, arrivals 138/84. -/
theorem cell7_arrivals :
    iter 138 117542674 = 1 ∧ iter 84 1057884065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117542674 ↔ P 1057884065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 137, value 2. -/
theorem cell7_meet : iter 137 117542674 = iter 137 1057884065 := by
  decide +kernel
/-- Cell 8 at j = 797: u = 419 + 797*512 = 408483, B = 235286290, arrivals 120/120. -/
theorem cell8_arrivals :
    iter 120 235286290 = 1 ∧ iter 120 2117576609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235286290 ↔ P 2117576609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 55, value 448193. -/
theorem cell8_meet : iter 55 235286290 = iter 55 2117576609 := by
  decide +kernel
/-- Cell 9 at j = 797: u = 675 + 797*1024 = 816803, B = 470478610, arrivals 178/178. -/
theorem cell9_arrivals :
    iter 178 470478610 = 1 ∧ iter 178 4234307489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470478610 ↔ P 4234307489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 39, value 2983979. -/
theorem cell9_meet : iter 39 470478610 = iter 39 4234307489 := by
  decide +kernel
/-- Cell 10 at j = 797: u = 163 + 797*2048 = 1632419, B = 940273426, arrivals 114/133. -/
theorem cell10_arrivals :
    iter 114 940273426 = 1 ∧ iter 133 8462460833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 940273426 ↔ P 8462460833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 940273426 ≠ iter k 8462460833 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 797: u = 1187 + 797*4096 = 3265699, B = 1881042706, arrivals 123/88. -/
theorem cell11_arrivals :
    iter 123 1881042706 = 1 ∧ iter 88 16929384353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1881042706 ↔ P 16929384353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1881042706 ≠ iter k 16929384353 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 797: u = 7331 + 797*8192 = 6536355, B = 3764940562, arrivals 124/181. -/
theorem cell12_arrivals :
    iter 124 3764940562 = 1 ∧ iter 181 33884465057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3764940562 ↔ P 33884465057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3764940562 ≠ iter k 33884465057 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 797: u = 3235 + 797*16384 = 13061283, B = 7523299090, arrivals 144/144. -/
theorem cell13_arrivals :
    iter 144 7523299090 = 1 ∧ iter 144 67709691809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7523299090 ↔ P 67709691809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 138, value 20. -/
theorem cell13_meet : iter 138 7523299090 = iter 138 67709691809 := by
  decide +kernel
/-- Cell 14 at j = 797: u = 11427 + 797*32768 = 26127523, B = 15049453330, arrivals 267/267. -/
theorem cell14_arrivals :
    iter 267 15049453330 = 1 ∧ iter 267 135445079969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15049453330 ↔ P 135445079969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 49, value 67952207. -/
theorem cell14_meet : iter 49 15049453330 = iter 49 135445079969 := by
  decide +kernel
/-- Cell 16 at j = 797: u = 27811 + 797*131072 = 104492195, B = 60187504402, arrivals 147/128. -/
theorem cell16_arrivals :
    iter 147 60187504402 = 1 ∧ iter 128 541687539617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60187504402 ↔ P 541687539617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 60187504402 ≠ iter k 541687539617 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 797: u = 224419 + 797*262144 = 209153187, B = 120472235794, arrivals 129/156. -/
theorem cell17_arrivals :
    iter 129 120472235794 = 1 ∧ iter 156 1084250122145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120472235794 ↔ P 1084250122145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 120472235794 ≠ iter k 1084250122145 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 797: u = 93347 + 797*524288 = 417950883, B = 240739708690, arrivals 130/225. -/
theorem cell18_arrivals :
    iter 130 240739708690 = 1 ∧ iter 225 2166657378209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240739708690 ↔ P 2166657378209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 240739708690 ≠ iter k 2166657378209 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 797: u = 409824419 + 797*452984832 = 361438735523, B = 208188711661330, arrivals 303/181. -/
theorem cell28_arrivals :
    iter 303 208188711661330 = 1 ∧ iter 181 1873698404951969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208188711661330 ↔ P 1873698404951969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 302, value 2. -/
theorem cell28_meet : iter 302 208188711661330 = iter 302 1873698404951969 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 797: [0, 3, 4, 6, 10, 11, 12, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 918226 ≠ iter k 8264033 ∧
    iter k 7351570 ≠ iter k 66164129 ∧
    iter k 14701330 ≠ iter k 132311969 ∧
    iter k 58818322 ≠ iter k 529364897 ∧
    iter k 940273426 ≠ iter k 8462460833 ∧
    iter k 1881042706 ≠ iter k 16929384353 ∧
    iter k 3764940562 ≠ iter k 33884465057 ∧
    iter k 60187504402 ≠ iter k 541687539617 ∧
    iter k 120472235794 ≠ iter k 1084250122145 ∧
    iter k 240739708690 ≠ iter k 2166657378209 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ797

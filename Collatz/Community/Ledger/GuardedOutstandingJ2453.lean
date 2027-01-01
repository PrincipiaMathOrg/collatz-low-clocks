set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2453.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2453, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2453 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2453.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2453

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










/-- Cell 0 at j = 2453: u = 0 + 2453*2 = 4906, B = 2825938, arrivals 101/185. -/
theorem cell0_arrivals :
    iter 101 2825938 = 1 ∧ iter 185 25433441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2825938 ↔ P 25433441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 184, value 2. -/
theorem cell0_meet : iter 184 2825938 = iter 184 25433441 := by
  decide +kernel
/-- Cell 1 at j = 2453: u = 1 + 2453*4 = 9813, B = 5652370, arrivals 113/105. -/
theorem cell1_arrivals :
    iter 113 5652370 = 1 ∧ iter 105 50871329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5652370 ↔ P 50871329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 112, value 2. -/
theorem cell1_meet : iter 112 5652370 = iter 112 50871329 := by
  decide +kernel
/-- Cell 2 at j = 2453: u = 7 + 2453*8 = 19631, B = 11307538, arrivals 160/76. -/
theorem cell2_arrivals :
    iter 160 11307538 = 1 ∧ iter 76 101767841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11307538 ↔ P 101767841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 159, value 2. -/
theorem cell2_meet : iter 159 11307538 = iter 159 101767841 := by
  decide +kernel
/-- Cell 3 at j = 2453: u = 11 + 2453*16 = 39259, B = 22613266, arrivals 161/180. -/
theorem cell3_arrivals :
    iter 161 22613266 = 1 ∧ iter 180 203519393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22613266 ↔ P 203519393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22613266 ≠ iter k 203519393 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2453: u = 19 + 2453*32 = 78515, B = 45224722, arrivals 135/162. -/
theorem cell4_arrivals :
    iter 135 45224722 = 1 ∧ iter 162 407022497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45224722 ↔ P 407022497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 45224722 ≠ iter k 407022497 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2453: u = 3 + 2453*64 = 156995, B = 90429202, arrivals 128/125. -/
theorem cell5_arrivals :
    iter 128 90429202 = 1 ∧ iter 125 813862817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90429202 ↔ P 813862817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 90429202 ≠ iter k 813862817 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2453: u = 99 + 2453*128 = 314083, B = 180911890, arrivals 129/107. -/
theorem cell6_arrivals :
    iter 129 180911890 = 1 ∧ iter 107 1628207009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180911890 ↔ P 1628207009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 128, value 2. -/
theorem cell6_meet : iter 128 180911890 = iter 128 1628207009 := by
  decide +kernel
/-- Cell 7 at j = 2453: u = 35 + 2453*256 = 628003, B = 361729810, arrivals 165/81. -/
theorem cell7_arrivals :
    iter 165 361729810 = 1 ∧ iter 81 3255568289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361729810 ↔ P 3255568289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 164, value 2. -/
theorem cell7_meet : iter 164 361729810 = iter 164 3255568289 := by
  decide +kernel
/-- Cell 8 at j = 2453: u = 419 + 2453*512 = 1256355, B = 723660562, arrivals 112/112. -/
theorem cell8_arrivals :
    iter 112 723660562 = 1 ∧ iter 112 6512945057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 723660562 ↔ P 6512945057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 30563903. -/
theorem cell8_meet : iter 22 723660562 = iter 22 6512945057 := by
  decide +kernel
/-- Cell 9 at j = 2453: u = 675 + 2453*1024 = 2512547, B = 1447227154, arrivals 132/186. -/
theorem cell9_arrivals :
    iter 132 1447227154 = 1 ∧ iter 186 13025044385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1447227154 ↔ P 13025044385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 185, value 2. -/
theorem cell9_meet : iter 185 1447227154 = iter 185 13025044385 := by
  decide +kernel
/-- Cell 10 at j = 2453: u = 163 + 2453*2048 = 5023907, B = 2893770514, arrivals 271/271. -/
theorem cell10_arrivals :
    iter 271 2893770514 = 1 ∧ iter 271 26043934625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2893770514 ↔ P 26043934625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 45, value 627174191. -/
theorem cell10_meet : iter 45 2893770514 = iter 45 26043934625 := by
  decide +kernel
/-- Cell 11 at j = 2453: u = 1187 + 2453*4096 = 10048675, B = 5788036882, arrivals 169/169. -/
theorem cell11_arrivals :
    iter 169 5788036882 = 1 ∧ iter 169 52092331937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5788036882 ↔ P 52092331937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 62, value 2325692. -/
theorem cell11_meet : iter 62 5788036882 = iter 62 52092331937 := by
  decide +kernel
/-- Cell 12 at j = 2453: u = 7331 + 2453*8192 = 20102307, B = 11578928914, arrivals 170/208. -/
theorem cell12_arrivals :
    iter 170 11578928914 = 1 ∧ iter 208 104210360225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11578928914 ↔ P 104210360225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 207, value 2. -/
theorem cell12_meet : iter 207 11578928914 = iter 207 104210360225 := by
  decide +kernel
/-- Cell 13 at j = 2453: u = 3235 + 2453*16384 = 40193187, B = 23151275794, arrivals 114/117. -/
theorem cell13_arrivals :
    iter 114 23151275794 = 1 ∧ iter 117 208361482145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23151275794 ↔ P 208361482145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23151275794 ≠ iter k 208361482145 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2453: u = 11427 + 2453*32768 = 80391331, B = 46305406738, arrivals 183/172. -/
theorem cell14_arrivals :
    iter 183 46305406738 = 1 ∧ iter 172 416748660641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46305406738 ↔ P 416748660641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 46305406738 ≠ iter k 416748660641 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2453: u = 27811 + 2453*131072 = 321547427, B = 185211318034, arrivals 323/239. -/
theorem cell16_arrivals :
    iter 323 185211318034 = 1 ∧ iter 239 1666901862305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185211318034 ↔ P 1666901862305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 322, value 2. -/
theorem cell16_meet : iter 322 185211318034 = iter 322 1666901862305 := by
  decide +kernel
/-- Cell 17 at j = 2453: u = 224419 + 2453*262144 = 643263651, B = 370519863058, arrivals 121/194. -/
theorem cell17_arrivals :
    iter 121 370519863058 = 1 ∧ iter 194 3334678767521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370519863058 ↔ P 3334678767521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 370519863058 ≠ iter k 3334678767521 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2453: u = 93347 + 2453*524288 = 1286171811, B = 740834963218, arrivals 122/241. -/
theorem cell18_arrivals :
    iter 122 740834963218 = 1 ∧ iter 241 6667514668961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 740834963218 ↔ P 6667514668961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 740834963218 ≠ iter k 6667514668961 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2453: u = 409824419 + 2453*452984832 = 1111581617315, B = 640271011573522, arrivals 181/181. -/
theorem cell28_arrivals :
    iter 181 640271011573522 = 1 ∧ iter 181 5762439104161697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 640271011573522 ↔ P 5762439104161697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 163, value 101. -/
theorem cell28_meet : iter 163 640271011573522 = iter 163 5762439104161697 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2453: [3, 4, 5, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 22613266 ≠ iter k 203519393 ∧
    iter k 45224722 ≠ iter k 407022497 ∧
    iter k 90429202 ≠ iter k 813862817 ∧
    iter k 23151275794 ≠ iter k 208361482145 ∧
    iter k 46305406738 ≠ iter k 416748660641 ∧
    iter k 370519863058 ≠ iter k 3334678767521 ∧
    iter k 740834963218 ≠ iter k 6667514668961 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2453

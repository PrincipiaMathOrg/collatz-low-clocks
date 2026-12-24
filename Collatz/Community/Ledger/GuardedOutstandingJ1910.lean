set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1910.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1910, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1910 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1910.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1910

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










/-- Cell 0 at j = 1910: u = 0 + 1910*2 = 3820, B = 2200402, arrivals 83/99. -/
theorem cell0_arrivals :
    iter 83 2200402 = 1 ∧ iter 99 19803617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2200402 ↔ P 19803617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 98, value 2. -/
theorem cell0_meet : iter 98 2200402 = iter 98 19803617 := by
  decide +kernel
/-- Cell 1 at j = 1910: u = 1 + 1910*4 = 7641, B = 4401298, arrivals 100/119. -/
theorem cell1_arrivals :
    iter 100 4401298 = 1 ∧ iter 119 39611681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4401298 ↔ P 39611681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4401298 ≠ iter k 39611681 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1910: u = 7 + 1910*8 = 15287, B = 8805394, arrivals 131/101. -/
theorem cell2_arrivals :
    iter 131 8805394 = 1 ∧ iter 101 79248545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8805394 ↔ P 79248545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 130, value 2. -/
theorem cell2_meet : iter 130 8805394 = iter 130 79248545 := by
  decide +kernel
/-- Cell 3 at j = 1910: u = 11 + 1910*16 = 30571, B = 17608978, arrivals 121/205. -/
theorem cell3_arrivals :
    iter 121 17608978 = 1 ∧ iter 205 158480801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17608978 ↔ P 158480801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 204, value 2. -/
theorem cell3_meet : iter 204 17608978 = iter 204 158480801 := by
  decide +kernel
/-- Cell 4 at j = 1910: u = 19 + 1910*32 = 61139, B = 35216146, arrivals 141/206. -/
theorem cell4_arrivals :
    iter 141 35216146 = 1 ∧ iter 206 316945313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35216146 ↔ P 316945313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35216146 ≠ iter k 316945313 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1910: u = 3 + 1910*64 = 122243, B = 70412050, arrivals 104/131. -/
theorem cell5_arrivals :
    iter 104 70412050 = 1 ∧ iter 131 633708449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70412050 ↔ P 633708449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 70412050 ≠ iter k 633708449 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1910: u = 99 + 1910*128 = 244579, B = 140877586, arrivals 105/105. -/
theorem cell6_arrivals :
    iter 105 140877586 = 1 ∧ iter 105 1267898273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140877586 ↔ P 1267898273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 48, value 141356. -/
theorem cell6_meet : iter 48 140877586 = iter 48 1267898273 := by
  decide +kernel
/-- Cell 7 at j = 1910: u = 35 + 1910*256 = 488995, B = 281661202, arrivals 136/71. -/
theorem cell7_arrivals :
    iter 136 281661202 = 1 ∧ iter 71 2534950817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281661202 ↔ P 2534950817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 281661202 ≠ iter k 2534950817 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1910: u = 419 + 1910*512 = 978339, B = 563523346, arrivals 153/153. -/
theorem cell8_arrivals :
    iter 153 563523346 = 1 ∧ iter 153 5071710113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563523346 ↔ P 5071710113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 39, value 96500828. -/
theorem cell8_meet : iter 39 563523346 = iter 39 5071710113 := by
  decide +kernel
/-- Cell 9 at j = 1910: u = 675 + 1910*1024 = 1956515, B = 1126952722, arrivals 92/92. -/
theorem cell9_arrivals :
    iter 92 1126952722 = 1 ∧ iter 92 10142574497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1126952722 ↔ P 10142574497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 52, value 17173640. -/
theorem cell9_meet : iter 52 1126952722 = iter 52 10142574497 := by
  decide +kernel
/-- Cell 10 at j = 1910: u = 163 + 1910*2048 = 3911843, B = 2253221650, arrivals 136/231. -/
theorem cell10_arrivals :
    iter 136 2253221650 = 1 ∧ iter 231 20278994849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2253221650 ↔ P 20278994849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2253221650 ≠ iter k 20278994849 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1910: u = 1187 + 1910*4096 = 7824547, B = 4506939154, arrivals 91/194. -/
theorem cell11_arrivals :
    iter 91 4506939154 = 1 ∧ iter 194 40562452385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4506939154 ↔ P 40562452385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4506939154 ≠ iter k 40562452385 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1910: u = 7331 + 1910*8192 = 15654051, B = 9016733458, arrivals 214/111. -/
theorem cell12_arrivals :
    iter 214 9016733458 = 1 ∧ iter 111 81150601121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9016733458 ↔ P 81150601121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9016733458 ≠ iter k 81150601121 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1910: u = 3235 + 1910*16384 = 31296675, B = 18026884882, arrivals 96/139. -/
theorem cell13_arrivals :
    iter 96 18026884882 = 1 ∧ iter 139 162241963937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18026884882 ↔ P 162241963937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18026884882 ≠ iter k 162241963937 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1910: u = 11427 + 1910*32768 = 62598307, B = 36056624914, arrivals 170/216. -/
theorem cell14_arrivals :
    iter 170 36056624914 = 1 ∧ iter 216 324509624225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36056624914 ↔ P 324509624225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 215, value 2. -/
theorem cell14_meet : iter 215 36056624914 = iter 215 324509624225 := by
  decide +kernel
/-- Cell 16 at j = 1910: u = 27811 + 1910*131072 = 250375331, B = 144216190738, arrivals 161/161. -/
theorem cell16_arrivals :
    iter 161 144216190738 = 1 ∧ iter 161 1297945716641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144216190738 ↔ P 1297945716641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 609786812. -/
theorem cell16_meet : iter 38 144216190738 = iter 38 1297945716641 := by
  decide +kernel
/-- Cell 17 at j = 1910: u = 224419 + 1910*262144 = 500919459, B = 288529608466, arrivals 127/154. -/
theorem cell17_arrivals :
    iter 127 288529608466 = 1 ∧ iter 154 2596766476193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288529608466 ↔ P 2596766476193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 288529608466 ≠ iter k 2596766476193 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1910: u = 93347 + 1910*524288 = 1001483427, B = 576854454034, arrivals 101/231. -/
theorem cell18_arrivals :
    iter 101 576854454034 = 1 ∧ iter 231 5191690086305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576854454034 ↔ P 5191690086305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 230, value 2. -/
theorem cell18_meet : iter 230 576854454034 = iter 230 5191690086305 := by
  decide +kernel
/-- Cell 28 at j = 1910: u = 409824419 + 1910*452984832 = 865610853539, B = 498591851638546, arrivals 271/206. -/
theorem cell28_arrivals :
    iter 271 498591851638546 = 1 ∧ iter 206 4487326664746913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498591851638546 ↔ P 4487326664746913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 498591851638546 ≠ iter k 4487326664746913 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1910: [1, 4, 5, 7, 10, 11, 12, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4401298 ≠ iter k 39611681 ∧
    iter k 35216146 ≠ iter k 316945313 ∧
    iter k 70412050 ≠ iter k 633708449 ∧
    iter k 281661202 ≠ iter k 2534950817 ∧
    iter k 2253221650 ≠ iter k 20278994849 ∧
    iter k 4506939154 ≠ iter k 40562452385 ∧
    iter k 9016733458 ≠ iter k 81150601121 ∧
    iter k 18026884882 ≠ iter k 162241963937 ∧
    iter k 288529608466 ≠ iter k 2596766476193 ∧
    iter k 498591851638546 ≠ iter k 4487326664746913 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1910

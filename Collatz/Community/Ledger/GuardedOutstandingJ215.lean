set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 215.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 215, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 215 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 215.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ215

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










/-- Cell 0 at j = 215: u = 0 + 215*2 = 430, B = 247762, arrivals 80/137. -/
theorem cell0_arrivals :
    iter 80 247762 = 1 ∧ iter 137 2229857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247762 ↔ P 2229857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 247762 ≠ iter k 2229857 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 215: u = 1 + 215*4 = 861, B = 496018, arrivals 119/81. -/
theorem cell1_arrivals :
    iter 119 496018 = 1 ∧ iter 81 4464161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496018 ↔ P 4464161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 118, value 2. -/
theorem cell1_meet : iter 118 496018 = iter 118 4464161 := by
  decide +kernel
/-- Cell 2 at j = 215: u = 7 + 215*8 = 1727, B = 994834, arrivals 101/109. -/
theorem cell2_arrivals :
    iter 101 994834 = 1 ∧ iter 109 8953505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 994834 ↔ P 8953505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 108, value 2. -/
theorem cell2_meet : iter 108 994834 = iter 108 8953505 := by
  decide +kernel
/-- Cell 3 at j = 215: u = 11 + 215*16 = 3451, B = 1987858, arrivals 64/132. -/
theorem cell3_arrivals :
    iter 64 1987858 = 1 ∧ iter 132 17890721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1987858 ↔ P 17890721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 131, value 2. -/
theorem cell3_meet : iter 131 1987858 = iter 131 17890721 := by
  decide +kernel
/-- Cell 4 at j = 215: u = 19 + 215*32 = 6899, B = 3973906, arrivals 95/87. -/
theorem cell4_arrivals :
    iter 95 3973906 = 1 ∧ iter 87 35765153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3973906 ↔ P 35765153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 94, value 2. -/
theorem cell4_meet : iter 94 3973906 = iter 94 35765153 := by
  decide +kernel
/-- Cell 5 at j = 215: u = 3 + 215*64 = 13763, B = 7927570, arrivals 66/142. -/
theorem cell5_arrivals :
    iter 66 7927570 = 1 ∧ iter 142 71348129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7927570 ↔ P 71348129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 141, value 2. -/
theorem cell5_meet : iter 141 7927570 = iter 141 71348129 := by
  decide +kernel
/-- Cell 6 at j = 215: u = 99 + 215*128 = 27619, B = 15908626, arrivals 86/113. -/
theorem cell6_arrivals :
    iter 86 15908626 = 1 ∧ iter 113 143177633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15908626 ↔ P 143177633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 15908626 ≠ iter k 143177633 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 215: u = 35 + 215*256 = 55075, B = 31723282, arrivals 133/114. -/
theorem cell7_arrivals :
    iter 133 31723282 = 1 ∧ iter 114 285509537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31723282 ↔ P 285509537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 31723282 ≠ iter k 285509537 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 215: u = 419 + 215*512 = 110499, B = 63647506, arrivals 164/256. -/
theorem cell8_arrivals :
    iter 164 63647506 = 1 ∧ iter 256 572827553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63647506 ↔ P 572827553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 255, value 2. -/
theorem cell8_meet : iter 255 63647506 = iter 255 572827553 := by
  decide +kernel
/-- Cell 9 at j = 215: u = 675 + 215*1024 = 220835, B = 127201042, arrivals 70/165. -/
theorem cell9_arrivals :
    iter 70 127201042 = 1 ∧ iter 165 1144809377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127201042 ↔ P 1144809377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 127201042 ≠ iter k 1144809377 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 215: u = 163 + 215*2048 = 440483, B = 253718290, arrivals 120/136. -/
theorem cell10_arrivals :
    iter 120 253718290 = 1 ∧ iter 136 2283464609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253718290 ↔ P 2283464609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 135, value 2. -/
theorem cell10_meet : iter 135 253718290 = iter 135 2283464609 := by
  decide +kernel
/-- Cell 11 at j = 215: u = 1187 + 215*4096 = 881827, B = 507932434, arrivals 91/105. -/
theorem cell11_arrivals :
    iter 91 507932434 = 1 ∧ iter 105 4571391905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507932434 ↔ P 4571391905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 104, value 2. -/
theorem cell11_meet : iter 104 507932434 = iter 104 4571391905 := by
  decide +kernel
/-- Cell 12 at j = 215: u = 7331 + 215*8192 = 1768611, B = 1018720018, arrivals 119/92. -/
theorem cell12_arrivals :
    iter 119 1018720018 = 1 ∧ iter 92 9168480161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1018720018 ↔ P 9168480161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1018720018 ≠ iter k 9168480161 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 215: u = 3235 + 215*16384 = 3525795, B = 2030858002, arrivals 234/196. -/
theorem cell13_arrivals :
    iter 234 2030858002 = 1 ∧ iter 196 18277722017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2030858002 ↔ P 18277722017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 233, value 2. -/
theorem cell13_meet : iter 233 2030858002 = iter 233 18277722017 := by
  decide +kernel
/-- Cell 14 at j = 215: u = 11427 + 215*32768 = 7056547, B = 4064571154, arrivals 94/124. -/
theorem cell14_arrivals :
    iter 94 4064571154 = 1 ∧ iter 124 36581140385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4064571154 ↔ P 36581140385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 123, value 2. -/
theorem cell14_meet : iter 123 4064571154 = iter 123 36581140385 := by
  decide +kernel
/-- Cell 16 at j = 215: u = 27811 + 215*131072 = 28208291, B = 16247975698, arrivals 153/180. -/
theorem cell16_arrivals :
    iter 153 16247975698 = 1 ∧ iter 180 146231781281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16247975698 ↔ P 146231781281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 16247975698 ≠ iter k 146231781281 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 215: u = 224419 + 215*262144 = 56585379, B = 32593178386, arrivals 181/192. -/
theorem cell17_arrivals :
    iter 181 32593178386 = 1 ∧ iter 192 293338605473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32593178386 ↔ P 293338605473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 32593178386 ≠ iter k 293338605473 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 215: u = 93347 + 215*524288 = 112815267, B = 64981593874, arrivals 125/128. -/
theorem cell18_arrivals :
    iter 125 64981593874 = 1 ∧ iter 128 584834344865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64981593874 ↔ P 584834344865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 64981593874 ≠ iter k 584834344865 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 215: u = 409824419 + 215*452984832 = 97801563299, B = 56333700460306, arrivals 263/263. -/
theorem cell28_arrivals :
    iter 263 56333700460306 = 1 ∧ iter 263 507003304142753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56333700460306 ↔ P 507003304142753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 13233044702. -/
theorem cell28_meet : iter 39 56333700460306 = iter 39 507003304142753 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 215: [0, 6, 7, 9, 12, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 247762 ≠ iter k 2229857 ∧
    iter k 15908626 ≠ iter k 143177633 ∧
    iter k 31723282 ≠ iter k 285509537 ∧
    iter k 127201042 ≠ iter k 1144809377 ∧
    iter k 1018720018 ≠ iter k 9168480161 ∧
    iter k 16247975698 ≠ iter k 146231781281 ∧
    iter k 32593178386 ≠ iter k 293338605473 ∧
    iter k 64981593874 ≠ iter k 584834344865 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ215

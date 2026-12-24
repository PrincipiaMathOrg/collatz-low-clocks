set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1511.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1511, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1511 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1511.  For the 13 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1511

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










/-- Cell 0 at j = 1511: u = 0 + 1511*2 = 3022, B = 1740754, arrivals 67/59. -/
theorem cell0_arrivals :
    iter 67 1740754 = 1 ∧ iter 59 15666785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1740754 ↔ P 15666785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 66, value 2. -/
theorem cell0_meet : iter 66 1740754 = iter 66 15666785 := by
  decide +kernel
/-- Cell 1 at j = 1511: u = 1 + 1511*4 = 6045, B = 3482002, arrivals 125/125. -/
theorem cell1_arrivals :
    iter 125 3482002 = 1 ∧ iter 125 31338017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3482002 ↔ P 31338017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 59, value 47. -/
theorem cell1_meet : iter 59 3482002 = iter 59 31338017 := by
  decide +kernel
/-- Cell 2 at j = 1511: u = 7 + 1511*8 = 12095, B = 6966802, arrivals 88/107. -/
theorem cell2_arrivals :
    iter 88 6966802 = 1 ∧ iter 107 62701217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6966802 ↔ P 62701217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6966802 ≠ iter k 62701217 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1511: u = 11 + 1511*16 = 24187, B = 13931794, arrivals 108/127. -/
theorem cell3_arrivals :
    iter 108 13931794 = 1 ∧ iter 127 125386145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13931794 ↔ P 125386145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13931794 ≠ iter k 125386145 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1511: u = 19 + 1511*32 = 48371, B = 27861778, arrivals 90/139. -/
theorem cell4_arrivals :
    iter 90 27861778 = 1 ∧ iter 139 250756001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27861778 ↔ P 250756001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 27861778 ≠ iter k 250756001 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1511: u = 3 + 1511*64 = 96707, B = 55703314, arrivals 137/159. -/
theorem cell5_arrivals :
    iter 137 55703314 = 1 ∧ iter 159 501329825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55703314 ↔ P 501329825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 158, value 2. -/
theorem cell5_meet : iter 158 55703314 = iter 158 501329825 := by
  decide +kernel
/-- Cell 6 at j = 1511: u = 99 + 1511*128 = 193507, B = 111460114, arrivals 130/149. -/
theorem cell6_arrivals :
    iter 130 111460114 = 1 ∧ iter 149 1003141025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111460114 ↔ P 1003141025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 111460114 ≠ iter k 1003141025 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1511: u = 35 + 1511*256 = 386851, B = 222826258, arrivals 169/150. -/
theorem cell7_arrivals :
    iter 169 222826258 = 1 ∧ iter 150 2005436321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222826258 ↔ P 2005436321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 222826258 ≠ iter k 2005436321 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1511: u = 419 + 1511*512 = 774051, B = 445853458, arrivals 113/170. -/
theorem cell8_arrivals :
    iter 113 445853458 = 1 ∧ iter 170 4012681121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445853458 ↔ P 4012681121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 445853458 ≠ iter k 4012681121 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1511: u = 675 + 1511*1024 = 1547939, B = 891612946, arrivals 163/190. -/
theorem cell9_arrivals :
    iter 163 891612946 = 1 ∧ iter 190 8024516513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 891612946 ↔ P 8024516513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 891612946 ≠ iter k 8024516513 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1511: u = 163 + 1511*2048 = 3094691, B = 1782542098, arrivals 115/142. -/
theorem cell10_arrivals :
    iter 115 1782542098 = 1 ∧ iter 142 16042878881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1782542098 ↔ P 16042878881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1782542098 ≠ iter k 16042878881 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1511: u = 1187 + 1511*4096 = 6190243, B = 3565580050, arrivals 219/219. -/
theorem cell11_arrivals :
    iter 219 3565580050 = 1 ∧ iter 219 32090220449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3565580050 ↔ P 32090220449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 173, value 5690. -/
theorem cell11_meet : iter 173 3565580050 = iter 173 32090220449 := by
  decide +kernel
/-- Cell 12 at j = 1511: u = 7331 + 1511*8192 = 12385443, B = 7134015250, arrivals 147/220. -/
theorem cell12_arrivals :
    iter 147 7134015250 = 1 ∧ iter 220 64206137249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7134015250 ↔ P 64206137249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7134015250 ≠ iter k 64206137249 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1511: u = 3235 + 1511*16384 = 24759459, B = 14261448466, arrivals 221/221. -/
theorem cell13_arrivals :
    iter 221 14261448466 = 1 ∧ iter 221 128353036193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14261448466 ↔ P 128353036193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 71, value 100730. -/
theorem cell13_meet : iter 71 14261448466 = iter 71 128353036193 := by
  decide +kernel
/-- Cell 14 at j = 1511: u = 11427 + 1511*32768 = 49523875, B = 28525752082, arrivals 222/157. -/
theorem cell14_arrivals :
    iter 222 28525752082 = 1 ∧ iter 157 256731768737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28525752082 ↔ P 256731768737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 28525752082 ≠ iter k 256731768737 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1511: u = 27811 + 1511*131072 = 198077603, B = 114092699410, arrivals 224/121. -/
theorem cell16_arrivals :
    iter 224 114092699410 = 1 ∧ iter 121 1026834294689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114092699410 ↔ P 1026834294689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 114092699410 ≠ iter k 1026834294689 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1511: u = 224419 + 1511*262144 = 396324003, B = 228282625810, arrivals 198/225. -/
theorem cell17_arrivals :
    iter 198 228282625810 = 1 ∧ iter 225 2054543632289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228282625810 ↔ P 2054543632289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 228282625810 ≠ iter k 2054543632289 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1511: u = 93347 + 1511*524288 = 792292515, B = 456360488722, arrivals 123/123. -/
theorem cell18_arrivals :
    iter 123 456360488722 = 1 ∧ iter 123 4107244398497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456360488722 ↔ P 4107244398497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 62, value 83846. -/
theorem cell18_meet : iter 62 456360488722 = iter 62 4107244398497 := by
  decide +kernel
/-- Cell 28 at j = 1511: u = 409824419 + 1511*452984832 = 684869905571, B = 394485065608978, arrivals 128/223. -/
theorem cell28_arrivals :
    iter 128 394485065608978 = 1 ∧ iter 223 3550365590480801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394485065608978 ↔ P 3550365590480801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 394485065608978 ≠ iter k 3550365590480801 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 13 opposite-parity cells at j = 1511: [2, 3, 4, 6, 7, 8, 9, 10, 12, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6966802 ≠ iter k 62701217 ∧
    iter k 13931794 ≠ iter k 125386145 ∧
    iter k 27861778 ≠ iter k 250756001 ∧
    iter k 111460114 ≠ iter k 1003141025 ∧
    iter k 222826258 ≠ iter k 2005436321 ∧
    iter k 445853458 ≠ iter k 4012681121 ∧
    iter k 891612946 ≠ iter k 8024516513 ∧
    iter k 1782542098 ≠ iter k 16042878881 ∧
    iter k 7134015250 ≠ iter k 64206137249 ∧
    iter k 28525752082 ≠ iter k 256731768737 ∧
    iter k 114092699410 ≠ iter k 1026834294689 ∧
    iter k 228282625810 ≠ iter k 2054543632289 ∧
    iter k 394485065608978 ≠ iter k 3550365590480801 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1511

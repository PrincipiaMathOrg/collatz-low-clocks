set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 83.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 83, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 83 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 83.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ83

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










/-- Cell 0 at j = 83: u = 0 + 83*2 = 166, B = 95698, arrivals 42/66. -/
theorem cell0_arrivals :
    iter 42 95698 = 1 ∧ iter 66 861281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95698 ↔ P 861281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 65, value 2. -/
theorem cell0_meet : iter 65 95698 = iter 65 861281 := by
  decide +kernel
/-- Cell 1 at j = 83: u = 1 + 83*4 = 333, B = 191890, arrivals 59/124. -/
theorem cell1_arrivals :
    iter 59 191890 = 1 ∧ iter 124 1727009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191890 ↔ P 1727009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 191890 ≠ iter k 1727009 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 83: u = 7 + 83*8 = 671, B = 386578, arrivals 68/136. -/
theorem cell2_arrivals :
    iter 68 386578 = 1 ∧ iter 136 3479201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386578 ↔ P 3479201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 135, value 2. -/
theorem cell2_meet : iter 135 386578 = iter 135 3479201 := by
  decide +kernel
/-- Cell 3 at j = 83: u = 11 + 83*16 = 1339, B = 771346, arrivals 164/91. -/
theorem cell3_arrivals :
    iter 164 771346 = 1 ∧ iter 91 6942113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 771346 ↔ P 6942113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 771346 ≠ iter k 6942113 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 83: u = 19 + 83*32 = 2675, B = 1540882, arrivals 122/73. -/
theorem cell4_arrivals :
    iter 122 1540882 = 1 ∧ iter 73 13867937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1540882 ↔ P 13867937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1540882 ≠ iter k 13867937 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 83: u = 3 + 83*64 = 5315, B = 3061522, arrivals 120/128. -/
theorem cell5_arrivals :
    iter 120 3061522 = 1 ∧ iter 128 27553697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3061522 ↔ P 27553697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 127, value 2. -/
theorem cell5_meet : iter 127 3061522 = iter 127 27553697 := by
  decide +kernel
/-- Cell 6 at j = 83: u = 99 + 83*128 = 10723, B = 6176530, arrivals 148/148. -/
theorem cell6_arrivals :
    iter 148 6176530 = 1 ∧ iter 148 55588769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6176530 ↔ P 55588769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 30953. -/
theorem cell6_meet : iter 33 6176530 = iter 33 55588769 := by
  decide +kernel
/-- Cell 7 at j = 83: u = 35 + 83*256 = 21283, B = 12259090, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 12259090 = 1 ∧ iter 122 110331809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12259090 ↔ P 110331809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 4142117. -/
theorem cell7_meet : iter 19 12259090 = iter 19 110331809 := by
  decide +kernel
/-- Cell 8 at j = 83: u = 419 + 83*512 = 42915, B = 24719122, arrivals 104/215. -/
theorem cell8_arrivals :
    iter 104 24719122 = 1 ∧ iter 215 222472097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24719122 ↔ P 222472097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 24719122 ≠ iter k 222472097 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 83: u = 675 + 83*1024 = 85667, B = 49344274, arrivals 97/97. -/
theorem cell9_arrivals :
    iter 97 49344274 = 1 ∧ iter 97 444098465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49344274 ↔ P 444098465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 74, value 3530. -/
theorem cell9_meet : iter 74 49344274 = iter 74 444098465 := by
  decide +kernel
/-- Cell 10 at j = 83: u = 163 + 83*2048 = 170147, B = 98004754, arrivals 152/152. -/
theorem cell10_arrivals :
    iter 152 98004754 = 1 ∧ iter 152 882042785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98004754 ↔ P 882042785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 42, value 699293. -/
theorem cell10_meet : iter 42 98004754 = iter 42 882042785 := by
  decide +kernel
/-- Cell 11 at j = 83: u = 1187 + 83*4096 = 341155, B = 196505362, arrivals 191/129. -/
theorem cell11_arrivals :
    iter 191 196505362 = 1 ∧ iter 129 1768548257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196505362 ↔ P 1768548257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 190, value 2. -/
theorem cell11_meet : iter 190 196505362 = iter 190 1768548257 := by
  decide +kernel
/-- Cell 12 at j = 83: u = 7331 + 83*8192 = 687267, B = 395865874, arrivals 78/100. -/
theorem cell12_arrivals :
    iter 78 395865874 = 1 ∧ iter 100 3562792865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395865874 ↔ P 3562792865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 99, value 2. -/
theorem cell12_meet : iter 99 395865874 = iter 99 3562792865 := by
  decide +kernel
/-- Cell 13 at j = 83: u = 3235 + 83*16384 = 1363107, B = 785149714, arrivals 98/220. -/
theorem cell13_arrivals :
    iter 98 785149714 = 1 ∧ iter 220 7066347425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 785149714 ↔ P 7066347425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 219, value 2. -/
theorem cell13_meet : iter 219 785149714 = iter 219 7066347425 := by
  decide +kernel
/-- Cell 14 at j = 83: u = 11427 + 83*32768 = 2731171, B = 1573154578, arrivals 194/175. -/
theorem cell14_arrivals :
    iter 194 1573154578 = 1 ∧ iter 175 14158391201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1573154578 ↔ P 14158391201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 1573154578 ≠ iter k 14158391201 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 83: u = 27811 + 83*131072 = 10906787, B = 6282309394, arrivals 223/223. -/
theorem cell16_arrivals :
    iter 223 6282309394 = 1 ∧ iter 223 56540784545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6282309394 ↔ P 56540784545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 27984467. -/
theorem cell16_meet : iter 30 6282309394 = iter 30 56540784545 := by
  decide +kernel
/-- Cell 17 at j = 83: u = 224419 + 83*262144 = 21982371, B = 12661845778, arrivals 121/178. -/
theorem cell17_arrivals :
    iter 121 12661845778 = 1 ∧ iter 178 113956612001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12661845778 ↔ P 113956612001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 12661845778 ≠ iter k 113956612001 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 83: u = 93347 + 83*524288 = 43609251, B = 25118928658, arrivals 160/263. -/
theorem cell18_arrivals :
    iter 160 25118928658 = 1 ∧ iter 263 226070357921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25118928658 ↔ P 226070357921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 25118928658 ≠ iter k 226070357921 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 83: u = 409824419 + 83*452984832 = 38007565475, B = 21892357713682, arrivals 176/176. -/
theorem cell28_arrivals :
    iter 176 21892357713682 = 1 ∧ iter 176 197031219423137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21892357713682 ↔ P 197031219423137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 75, value 260933168. -/
theorem cell28_meet : iter 75 21892357713682 = iter 75 197031219423137 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 83: [1, 3, 4, 8, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 191890 ≠ iter k 1727009 ∧
    iter k 771346 ≠ iter k 6942113 ∧
    iter k 1540882 ≠ iter k 13867937 ∧
    iter k 24719122 ≠ iter k 222472097 ∧
    iter k 1573154578 ≠ iter k 14158391201 ∧
    iter k 12661845778 ≠ iter k 113956612001 ∧
    iter k 25118928658 ≠ iter k 226070357921 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ83

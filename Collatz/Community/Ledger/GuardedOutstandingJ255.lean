set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 255.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 255, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 255 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 255.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ255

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










/-- Cell 0 at j = 255: u = 0 + 255*2 = 510, B = 293842, arrivals 142/123. -/
theorem cell0_arrivals :
    iter 142 293842 = 1 ∧ iter 123 2644577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293842 ↔ P 2644577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 293842 ≠ iter k 2644577 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 255: u = 1 + 255*4 = 1021, B = 588178, arrivals 124/124. -/
theorem cell1_arrivals :
    iter 124 588178 = 1 ∧ iter 124 5293601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588178 ↔ P 5293601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 28, value 3494. -/
theorem cell1_meet : iter 28 588178 = iter 28 5293601 := by
  decide +kernel
/-- Cell 2 at j = 255: u = 7 + 255*8 = 2047, B = 1179154, arrivals 52/87. -/
theorem cell2_arrivals :
    iter 52 1179154 = 1 ∧ iter 87 10612385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1179154 ↔ P 10612385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1179154 ≠ iter k 10612385 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 255: u = 11 + 255*16 = 4091, B = 2356498, arrivals 107/88. -/
theorem cell3_arrivals :
    iter 107 2356498 = 1 ∧ iter 88 21208481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2356498 ↔ P 21208481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2356498 ≠ iter k 21208481 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 255: u = 19 + 255*32 = 8179, B = 4711186, arrivals 89/89. -/
theorem cell4_arrivals :
    iter 89 4711186 = 1 ∧ iter 89 42400673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4711186 ↔ P 42400673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 67, value 533. -/
theorem cell4_meet : iter 67 4711186 = iter 67 42400673 := by
  decide +kernel
/-- Cell 5 at j = 255: u = 3 + 255*64 = 16323, B = 9402130, arrivals 120/90. -/
theorem cell5_arrivals :
    iter 120 9402130 = 1 ∧ iter 90 84619169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9402130 ↔ P 84619169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 119, value 2. -/
theorem cell5_meet : iter 119 9402130 = iter 119 84619169 := by
  decide +kernel
/-- Cell 6 at j = 255: u = 99 + 255*128 = 32739, B = 18857746, arrivals 194/56. -/
theorem cell6_arrivals :
    iter 194 18857746 = 1 ∧ iter 56 169719713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18857746 ↔ P 169719713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 193, value 2. -/
theorem cell6_meet : iter 193 18857746 = iter 193 169719713 := by
  decide +kernel
/-- Cell 7 at j = 255: u = 35 + 255*256 = 65315, B = 37621522, arrivals 92/92. -/
theorem cell7_arrivals :
    iter 92 37621522 = 1 ∧ iter 92 338593697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37621522 ↔ P 338593697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 8474402. -/
theorem cell7_meet : iter 18 37621522 = iter 18 338593697 := by
  decide +kernel
/-- Cell 8 at j = 255: u = 419 + 255*512 = 130979, B = 75443986, arrivals 104/93. -/
theorem cell8_arrivals :
    iter 104 75443986 = 1 ∧ iter 93 678995873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75443986 ↔ P 678995873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 75443986 ≠ iter k 678995873 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 255: u = 675 + 255*1024 = 261795, B = 150794002, arrivals 159/121. -/
theorem cell9_arrivals :
    iter 159 150794002 = 1 ∧ iter 121 1357146017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150794002 ↔ P 1357146017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 158, value 2. -/
theorem cell9_meet : iter 158 150794002 = iter 158 1357146017 := by
  decide +kernel
/-- Cell 10 at j = 255: u = 163 + 255*2048 = 522403, B = 300904210, arrivals 152/152. -/
theorem cell10_arrivals :
    iter 152 300904210 = 1 ∧ iter 152 2708137889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300904210 ↔ P 2708137889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 61, value 8957. -/
theorem cell10_meet : iter 61 300904210 = iter 61 2708137889 := by
  decide +kernel
/-- Cell 11 at j = 255: u = 1187 + 255*4096 = 1045667, B = 602304274, arrivals 199/199. -/
theorem cell11_arrivals :
    iter 199 602304274 = 1 ∧ iter 199 5420738465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602304274 ↔ P 5420738465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 100, value 3071. -/
theorem cell11_meet : iter 100 602304274 = iter 100 5420738465 := by
  decide +kernel
/-- Cell 12 at j = 255: u = 7331 + 255*8192 = 2096291, B = 1207463698, arrivals 154/143. -/
theorem cell12_arrivals :
    iter 154 1207463698 = 1 ∧ iter 143 10867173281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1207463698 ↔ P 10867173281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1207463698 ≠ iter k 10867173281 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 255: u = 3235 + 255*16384 = 4181155, B = 2408345362, arrivals 128/128. -/
theorem cell13_arrivals :
    iter 128 2408345362 = 1 ∧ iter 128 21675108257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2408345362 ↔ P 21675108257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 49, value 32622932. -/
theorem cell13_meet : iter 49 2408345362 = iter 49 21675108257 := by
  decide +kernel
/-- Cell 14 at j = 255: u = 11427 + 255*32768 = 8367267, B = 4819545874, arrivals 210/183. -/
theorem cell14_arrivals :
    iter 210 4819545874 = 1 ∧ iter 183 43375912865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4819545874 ↔ P 43375912865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 4819545874 ≠ iter k 43375912865 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 255: u = 27811 + 255*131072 = 33451171, B = 19267874578, arrivals 128/131. -/
theorem cell16_arrivals :
    iter 128 19267874578 = 1 ∧ iter 131 173410871201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19267874578 ↔ P 173410871201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 19267874578 ≠ iter k 173410871201 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 255: u = 224419 + 255*262144 = 67071139, B = 38632976146, arrivals 205/186. -/
theorem cell17_arrivals :
    iter 205 38632976146 = 1 ∧ iter 186 347696785313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38632976146 ↔ P 347696785313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 38632976146 ≠ iter k 347696785313 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 255: u = 93347 + 255*524288 = 133786787, B = 77061189394, arrivals 117/117. -/
theorem cell18_arrivals :
    iter 117 77061189394 = 1 ∧ iter 117 693550704545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77061189394 ↔ P 693550704545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 91, value 91955. -/
theorem cell18_meet : iter 91 77061189394 = iter 91 693550704545 := by
  decide +kernel
/-- Cell 28 at j = 255: u = 409824419 + 255*452984832 = 115920956579, B = 66770470989586, arrivals 173/192. -/
theorem cell28_arrivals :
    iter 173 66770470989586 = 1 ∧ iter 192 600934238906273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66770470989586 ↔ P 600934238906273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 66770470989586 ≠ iter k 600934238906273 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 255: [0, 2, 3, 8, 12, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 293842 ≠ iter k 2644577 ∧
    iter k 1179154 ≠ iter k 10612385 ∧
    iter k 2356498 ≠ iter k 21208481 ∧
    iter k 75443986 ≠ iter k 678995873 ∧
    iter k 1207463698 ≠ iter k 10867173281 ∧
    iter k 4819545874 ≠ iter k 43375912865 ∧
    iter k 19267874578 ≠ iter k 173410871201 ∧
    iter k 38632976146 ≠ iter k 347696785313 ∧
    iter k 66770470989586 ≠ iter k 600934238906273 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ255

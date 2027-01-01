set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2826.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2826, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2826 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2826.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2826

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










/-- Cell 0 at j = 2826: u = 0 + 2826*2 = 5652, B = 3255634, arrivals 109/109. -/
theorem cell0_arrivals :
    iter 109 3255634 = 1 ∧ iter 109 29300705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3255634 ↔ P 29300705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 29, value 87014. -/
theorem cell0_meet : iter 29 3255634 = iter 29 29300705 := by
  decide +kernel
/-- Cell 1 at j = 2826: u = 1 + 2826*4 = 11305, B = 6511762, arrivals 48/83. -/
theorem cell1_arrivals :
    iter 48 6511762 = 1 ∧ iter 83 58605857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6511762 ↔ P 58605857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6511762 ≠ iter k 58605857 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2826: u = 7 + 2826*8 = 22615, B = 13026322, arrivals 146/138. -/
theorem cell2_arrivals :
    iter 146 13026322 = 1 ∧ iter 138 117236897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13026322 ↔ P 117236897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 13026322 = iter 145 117236897 := by
  decide +kernel
/-- Cell 3 at j = 2826: u = 11 + 2826*16 = 45227, B = 26050834, arrivals 82/120. -/
theorem cell3_arrivals :
    iter 82 26050834 = 1 ∧ iter 120 234457505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26050834 ↔ P 234457505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 119, value 2. -/
theorem cell3_meet : iter 119 26050834 = iter 119 234457505 := by
  decide +kernel
/-- Cell 4 at j = 2826: u = 19 + 2826*32 = 90451, B = 52099858, arrivals 51/83. -/
theorem cell4_arrivals :
    iter 51 52099858 = 1 ∧ iter 83 468898721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52099858 ↔ P 468898721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 82, value 2. -/
theorem cell4_meet : iter 82 52099858 = iter 82 468898721 := by
  decide +kernel
/-- Cell 5 at j = 2826: u = 3 + 2826*64 = 180867, B = 104179474, arrivals 122/160. -/
theorem cell5_arrivals :
    iter 122 104179474 = 1 ∧ iter 160 937615265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104179474 ↔ P 937615265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 159, value 2. -/
theorem cell5_meet : iter 159 104179474 = iter 159 937615265 := by
  decide +kernel
/-- Cell 6 at j = 2826: u = 99 + 2826*128 = 361827, B = 208412434, arrivals 85/172. -/
theorem cell6_arrivals :
    iter 85 208412434 = 1 ∧ iter 172 1875711905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208412434 ↔ P 1875711905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 208412434 ≠ iter k 1875711905 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2826: u = 35 + 2826*256 = 723491, B = 416730898, arrivals 181/181. -/
theorem cell7_arrivals :
    iter 181 416730898 = 1 ∧ iter 181 3750578081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416730898 ↔ P 3750578081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 28, value 66827612. -/
theorem cell7_meet : iter 28 416730898 = iter 28 3750578081 := by
  decide +kernel
/-- Cell 8 at j = 2826: u = 419 + 2826*512 = 1447331, B = 833662738, arrivals 125/228. -/
theorem cell8_arrivals :
    iter 125 833662738 = 1 ∧ iter 228 7502964641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 833662738 ↔ P 7502964641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 833662738 ≠ iter k 7502964641 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2826: u = 675 + 2826*1024 = 2894499, B = 1667231506, arrivals 153/153. -/
theorem cell9_arrivals :
    iter 153 1667231506 = 1 ∧ iter 153 15005083553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1667231506 ↔ P 15005083553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 66839951. -/
theorem cell9_meet : iter 30 1667231506 = iter 30 15005083553 := by
  decide +kernel
/-- Cell 10 at j = 2826: u = 163 + 2826*2048 = 5787811, B = 3333779218, arrivals 165/157. -/
theorem cell10_arrivals :
    iter 165 3333779218 = 1 ∧ iter 157 30004012961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3333779218 ↔ P 30004012961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 3333779218 = iter 164 30004012961 := by
  decide +kernel
/-- Cell 11 at j = 2826: u = 1187 + 2826*4096 = 11576483, B = 6668054290, arrivals 155/155. -/
theorem cell11_arrivals :
    iter 155 6668054290 = 1 ∧ iter 155 60012488609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6668054290 ↔ P 60012488609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 28194419. -/
theorem cell11_meet : iter 38 6668054290 = iter 38 60012488609 := by
  decide +kernel
/-- Cell 12 at j = 2826: u = 7331 + 2826*8192 = 23157923, B = 13338963730, arrivals 129/167. -/
theorem cell12_arrivals :
    iter 129 13338963730 = 1 ∧ iter 167 120050673569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13338963730 ↔ P 120050673569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 166, value 2. -/
theorem cell12_meet : iter 166 13338963730 = iter 166 120050673569 := by
  decide +kernel
/-- Cell 13 at j = 2826: u = 3235 + 2826*16384 = 46304419, B = 26671345426, arrivals 187/187. -/
theorem cell13_arrivals :
    iter 187 26671345426 = 1 ∧ iter 187 240042108833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26671345426 ↔ P 240042108833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 127, value 182. -/
theorem cell13_meet : iter 127 26671345426 = iter 127 240042108833 := by
  decide +kernel
/-- Cell 14 at j = 2826: u = 11427 + 2826*32768 = 92613795, B = 53345546002, arrivals 161/234. -/
theorem cell14_arrivals :
    iter 161 53345546002 = 1 ∧ iter 234 480109914017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53345546002 ↔ P 480109914017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53345546002 ≠ iter k 480109914017 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2826: u = 27811 + 2826*131072 = 370437283, B = 213371875090, arrivals 190/190. -/
theorem cell16_arrivals :
    iter 190 213371875090 = 1 ∧ iter 190 1920346875809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213371875090 ↔ P 1920346875809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 56, value 2508932. -/
theorem cell16_meet : iter 56 213371875090 = iter 56 1920346875809 := by
  decide +kernel
/-- Cell 17 at j = 2826: u = 224419 + 2826*262144 = 741043363, B = 426840977170, arrivals 134/237. -/
theorem cell17_arrivals :
    iter 134 426840977170 = 1 ∧ iter 237 3841568794529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426840977170 ↔ P 3841568794529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 426840977170 ≠ iter k 3841568794529 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2826: u = 93347 + 2826*524288 = 1481731235, B = 853477191442, arrivals 192/360. -/
theorem cell18_arrivals :
    iter 192 853477191442 = 1 ∧ iter 360 7681294722977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 853477191442 ↔ P 7681294722977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 359, value 2. -/
theorem cell18_meet : iter 359 853477191442 = iter 359 7681294722977 := by
  decide +kernel
/-- Cell 28 at j = 2826: u = 409824419 + 2826*452984832 = 1280544959651, B = 737593896759058, arrivals 235/254. -/
theorem cell28_arrivals :
    iter 235 737593896759058 = 1 ∧ iter 254 6638345070831521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 737593896759058 ↔ P 6638345070831521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 737593896759058 ≠ iter k 6638345070831521 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2826: [1, 6, 8, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6511762 ≠ iter k 58605857 ∧
    iter k 208412434 ≠ iter k 1875711905 ∧
    iter k 833662738 ≠ iter k 7502964641 ∧
    iter k 53345546002 ≠ iter k 480109914017 ∧
    iter k 426840977170 ≠ iter k 3841568794529 ∧
    iter k 737593896759058 ≠ iter k 6638345070831521 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell8_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2826

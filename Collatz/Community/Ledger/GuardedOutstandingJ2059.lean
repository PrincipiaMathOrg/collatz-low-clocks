set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2059.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2059, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2059 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2059.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2059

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










/-- Cell 0 at j = 2059: u = 0 + 2059*2 = 4118, B = 2372050, arrivals 99/172. -/
theorem cell0_arrivals :
    iter 99 2372050 = 1 ∧ iter 172 21348449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2372050 ↔ P 21348449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2372050 ≠ iter k 21348449 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2059: u = 1 + 2059*4 = 8237, B = 4744594, arrivals 100/73. -/
theorem cell1_arrivals :
    iter 100 4744594 = 1 ∧ iter 73 42701345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4744594 ↔ P 42701345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4744594 ≠ iter k 42701345 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2059: u = 7 + 2059*8 = 16479, B = 9491986, arrivals 117/117. -/
theorem cell2_arrivals :
    iter 117 9491986 = 1 ∧ iter 117 85427873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9491986 ↔ P 85427873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 58, value 20342. -/
theorem cell2_meet : iter 58 9491986 = iter 58 85427873 := by
  decide +kernel
/-- Cell 3 at j = 2059: u = 11 + 2059*16 = 32955, B = 18982162, arrivals 72/156. -/
theorem cell3_arrivals :
    iter 72 18982162 = 1 ∧ iter 156 170839457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18982162 ↔ P 170839457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 155, value 2. -/
theorem cell3_meet : iter 155 18982162 = iter 155 170839457 := by
  decide +kernel
/-- Cell 4 at j = 2059: u = 19 + 2059*32 = 65907, B = 37962514, arrivals 103/203. -/
theorem cell4_arrivals :
    iter 103 37962514 = 1 ∧ iter 203 341662625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37962514 ↔ P 341662625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 202, value 2. -/
theorem cell4_meet : iter 202 37962514 = iter 202 341662625 := by
  decide +kernel
/-- Cell 5 at j = 2059: u = 3 + 2059*64 = 131779, B = 75904786, arrivals 77/77. -/
theorem cell5_arrivals :
    iter 77 75904786 = 1 ∧ iter 77 683143073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75904786 ↔ P 683143073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 54, value 10712. -/
theorem cell5_meet : iter 54 75904786 = iter 54 683143073 := by
  decide +kernel
/-- Cell 6 at j = 2059: u = 99 + 2059*128 = 263651, B = 151863058, arrivals 216/216. -/
theorem cell6_arrivals :
    iter 216 151863058 = 1 ∧ iter 216 1366767521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151863058 ↔ P 1366767521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 20547839. -/
theorem cell6_meet : iter 33 151863058 = iter 33 1366767521 := by
  decide +kernel
/-- Cell 7 at j = 2059: u = 35 + 2059*256 = 527139, B = 303632146, arrivals 144/122. -/
theorem cell7_arrivals :
    iter 144 303632146 = 1 ∧ iter 122 2732689313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303632146 ↔ P 2732689313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 143, value 2. -/
theorem cell7_meet : iter 143 303632146 = iter 143 2732689313 := by
  decide +kernel
/-- Cell 8 at j = 2059: u = 419 + 2059*512 = 1054627, B = 607465234, arrivals 123/91. -/
theorem cell8_arrivals :
    iter 123 607465234 = 1 ∧ iter 91 5467187105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607465234 ↔ P 5467187105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 122, value 2. -/
theorem cell8_meet : iter 122 607465234 = iter 122 5467187105 := by
  decide +kernel
/-- Cell 9 at j = 2059: u = 675 + 2059*1024 = 2109091, B = 1214836498, arrivals 124/124. -/
theorem cell9_arrivals :
    iter 124 1214836498 = 1 ∧ iter 124 10933528481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1214836498 ↔ P 10933528481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 4058606. -/
theorem cell9_meet : iter 32 1214836498 = iter 32 10933528481 := by
  decide +kernel
/-- Cell 10 at j = 2059: u = 163 + 2059*2048 = 4216995, B = 2428989202, arrivals 182/147. -/
theorem cell10_arrivals :
    iter 182 2428989202 = 1 ∧ iter 147 21860902817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2428989202 ↔ P 21860902817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2428989202 ≠ iter k 21860902817 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2059: u = 1187 + 2059*4096 = 8434851, B = 4858474258, arrivals 210/210. -/
theorem cell11_arrivals :
    iter 210 4858474258 = 1 ∧ iter 210 43726268321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4858474258 ↔ P 43726268321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 100, value 8255. -/
theorem cell11_meet : iter 100 4858474258 = iter 100 43726268321 := by
  decide +kernel
/-- Cell 12 at j = 2059: u = 7331 + 2059*8192 = 16874659, B = 9719803666, arrivals 146/146. -/
theorem cell12_arrivals :
    iter 146 9719803666 = 1 ∧ iter 146 87478232993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9719803666 ↔ P 87478232993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 51, value 1219097. -/
theorem cell12_meet : iter 51 9719803666 = iter 51 87478232993 := by
  decide +kernel
/-- Cell 13 at j = 2059: u = 3235 + 2059*16384 = 33737891, B = 19433025298, arrivals 150/180. -/
theorem cell13_arrivals :
    iter 150 19433025298 = 1 ∧ iter 180 174897227681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19433025298 ↔ P 174897227681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 179, value 2. -/
theorem cell13_meet : iter 179 19433025298 = iter 179 174897227681 := by
  decide +kernel
/-- Cell 14 at j = 2059: u = 11427 + 2059*32768 = 67480739, B = 38868905746, arrivals 86/151. -/
theorem cell14_arrivals :
    iter 86 38868905746 = 1 ∧ iter 151 349820151713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38868905746 ↔ P 349820151713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38868905746 ≠ iter k 349820151713 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2059: u = 27811 + 2059*131072 = 269905059, B = 155465314066, arrivals 153/188. -/
theorem cell16_arrivals :
    iter 153 155465314066 = 1 ∧ iter 188 1399187826593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155465314066 ↔ P 1399187826593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 155465314066 ≠ iter k 1399187826593 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2059: u = 224419 + 2059*262144 = 539978915, B = 311027855122, arrivals 189/227. -/
theorem cell17_arrivals :
    iter 189 311027855122 = 1 ∧ iter 227 2799250696097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311027855122 ↔ P 2799250696097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 226, value 2. -/
theorem cell17_meet : iter 226 311027855122 = iter 226 2799250696097 := by
  decide +kernel
/-- Cell 18 at j = 2059: u = 93347 + 2059*524288 = 1079602339, B = 621850947346, arrivals 190/155. -/
theorem cell18_arrivals :
    iter 190 621850947346 = 1 ∧ iter 155 5596658526113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 621850947346 ↔ P 5596658526113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 621850947346 ≠ iter k 5596658526113 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2059: u = 409824419 + 2059*452984832 = 933105593507, B = 537468821860114, arrivals 206/206. -/
theorem cell28_arrivals :
    iter 206 537468821860114 = 1 ∧ iter 206 4837219396741025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537468821860114 ↔ P 4837219396741025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 319580164631. -/
theorem cell28_meet : iter 44 537468821860114 = iter 44 4837219396741025 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2059: [0, 1, 10, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2372050 ≠ iter k 21348449 ∧
    iter k 4744594 ≠ iter k 42701345 ∧
    iter k 2428989202 ≠ iter k 21860902817 ∧
    iter k 38868905746 ≠ iter k 349820151713 ∧
    iter k 155465314066 ≠ iter k 1399187826593 ∧
    iter k 621850947346 ≠ iter k 5596658526113 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2059

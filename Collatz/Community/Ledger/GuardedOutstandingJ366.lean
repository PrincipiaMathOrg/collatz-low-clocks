set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 366.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 366, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 366 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 366.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ366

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










/-- Cell 0 at j = 366: u = 0 + 366*2 = 732, B = 421714, arrivals 160/71. -/
theorem cell0_arrivals :
    iter 160 421714 = 1 ∧ iter 71 3795425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421714 ↔ P 3795425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 421714 ≠ iter k 3795425 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 366: u = 1 + 366*4 = 1465, B = 843922, arrivals 58/58. -/
theorem cell1_arrivals :
    iter 58 843922 = 1 ∧ iter 58 7595297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 843922 ↔ P 7595297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 20, value 15842. -/
theorem cell1_meet : iter 20 843922 = iter 20 7595297 := by
  decide +kernel
/-- Cell 2 at j = 366: u = 7 + 366*8 = 2935, B = 1690642, arrivals 59/181. -/
theorem cell2_arrivals :
    iter 59 1690642 = 1 ∧ iter 181 15215777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1690642 ↔ P 15215777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 180, value 2. -/
theorem cell2_meet : iter 180 1690642 = iter 180 15215777 := by
  decide +kernel
/-- Cell 3 at j = 366: u = 11 + 366*16 = 5867, B = 3379474, arrivals 106/63. -/
theorem cell3_arrivals :
    iter 106 3379474 = 1 ∧ iter 63 30415265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3379474 ↔ P 30415265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3379474 ≠ iter k 30415265 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 366: u = 19 + 366*32 = 11731, B = 6757138, arrivals 75/75. -/
theorem cell4_arrivals :
    iter 75 6757138 = 1 ∧ iter 75 60814241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6757138 ↔ P 60814241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 37, value 57143. -/
theorem cell4_meet : iter 37 6757138 = iter 37 60814241 := by
  decide +kernel
/-- Cell 5 at j = 366: u = 3 + 366*64 = 23427, B = 13494034, arrivals 146/184. -/
theorem cell5_arrivals :
    iter 146 13494034 = 1 ∧ iter 184 121446305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13494034 ↔ P 121446305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 183, value 2. -/
theorem cell5_meet : iter 183 13494034 = iter 183 121446305 := by
  decide +kernel
/-- Cell 6 at j = 366: u = 99 + 366*128 = 46947, B = 27041554, arrivals 174/174. -/
theorem cell6_arrivals :
    iter 174 27041554 = 1 ∧ iter 174 243373985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27041554 ↔ P 243373985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 85, value 167276. -/
theorem cell6_meet : iter 85 27041554 = iter 85 243373985 := by
  decide +kernel
/-- Cell 7 at j = 366: u = 35 + 366*256 = 93731, B = 53989138, arrivals 167/94. -/
theorem cell7_arrivals :
    iter 167 53989138 = 1 ∧ iter 94 485902241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53989138 ↔ P 485902241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 53989138 ≠ iter k 485902241 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 366: u = 419 + 366*512 = 187811, B = 108179218, arrivals 168/168. -/
theorem cell8_arrivals :
    iter 168 108179218 = 1 ∧ iter 168 973612961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108179218 ↔ P 973612961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 12183905. -/
theorem cell8_meet : iter 19 108179218 = iter 19 973612961 := by
  decide +kernel
/-- Cell 9 at j = 366: u = 675 + 366*1024 = 375459, B = 216264466, arrivals 169/131. -/
theorem cell9_arrivals :
    iter 169 216264466 = 1 ∧ iter 131 1946380193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216264466 ↔ P 1946380193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 168, value 2. -/
theorem cell9_meet : iter 168 216264466 = iter 168 1946380193 := by
  decide +kernel
/-- Cell 10 at j = 366: u = 163 + 366*2048 = 749731, B = 431845138, arrivals 124/189. -/
theorem cell10_arrivals :
    iter 124 431845138 = 1 ∧ iter 189 3886606241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431845138 ↔ P 3886606241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 431845138 ≠ iter k 3886606241 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 366: u = 1187 + 366*4096 = 1500323, B = 864186130, arrivals 163/182. -/
theorem cell11_arrivals :
    iter 163 864186130 = 1 ∧ iter 182 7777675169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 864186130 ↔ P 7777675169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 864186130 ≠ iter k 7777675169 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 366: u = 7331 + 366*8192 = 3005603, B = 1731227410, arrivals 180/172. -/
theorem cell12_arrivals :
    iter 180 1731227410 = 1 ∧ iter 172 15581046689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1731227410 ↔ P 15581046689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 179, value 2. -/
theorem cell12_meet : iter 179 1731227410 = iter 179 15581046689 := by
  decide +kernel
/-- Cell 13 at j = 366: u = 3235 + 366*16384 = 5999779, B = 3455872786, arrivals 116/154. -/
theorem cell13_arrivals :
    iter 116 3455872786 = 1 ∧ iter 154 31102855073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3455872786 ↔ P 31102855073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 3455872786 = iter 153 31102855073 := by
  decide +kernel
/-- Cell 14 at j = 366: u = 11427 + 366*32768 = 12004515, B = 6914600722, arrivals 128/120. -/
theorem cell14_arrivals :
    iter 128 6914600722 = 1 ∧ iter 120 62231406497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6914600722 ↔ P 62231406497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 127, value 2. -/
theorem cell14_meet : iter 127 6914600722 = iter 127 62231406497 := by
  decide +kernel
/-- Cell 16 at j = 366: u = 27811 + 366*131072 = 48000163, B = 27648093970, arrivals 187/122. -/
theorem cell16_arrivals :
    iter 187 27648093970 = 1 ∧ iter 122 248832845729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27648093970 ↔ P 248832845729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 27648093970 ≠ iter k 248832845729 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 366: u = 224419 + 366*262144 = 96169123, B = 55393414930, arrivals 88/139. -/
theorem cell17_arrivals :
    iter 88 55393414930 = 1 ∧ iter 139 498540734369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55393414930 ↔ P 498540734369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 55393414930 ≠ iter k 498540734369 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 366: u = 93347 + 366*524288 = 191982755, B = 110582066962, arrivals 205/173. -/
theorem cell18_arrivals :
    iter 205 110582066962 = 1 ∧ iter 173 995238602657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110582066962 ↔ P 995238602657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 204, value 2. -/
theorem cell18_meet : iter 204 110582066962 = iter 204 995238602657 := by
  decide +kernel
/-- Cell 28 at j = 366: u = 409824419 + 366*452984832 = 166202272931, B = 95732509208338, arrivals 210/202. -/
theorem cell28_arrivals :
    iter 210 95732509208338 = 1 ∧ iter 202 861592582875041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95732509208338 ↔ P 861592582875041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 209, value 2. -/
theorem cell28_meet : iter 209 95732509208338 = iter 209 861592582875041 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 366: [0, 3, 7, 10, 11, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 421714 ≠ iter k 3795425 ∧
    iter k 3379474 ≠ iter k 30415265 ∧
    iter k 53989138 ≠ iter k 485902241 ∧
    iter k 431845138 ≠ iter k 3886606241 ∧
    iter k 864186130 ≠ iter k 7777675169 ∧
    iter k 27648093970 ≠ iter k 248832845729 ∧
    iter k 55393414930 ≠ iter k 498540734369 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ366

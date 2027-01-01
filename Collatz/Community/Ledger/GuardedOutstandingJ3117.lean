set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3117.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3117, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3117 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3117.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3117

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










/-- Cell 0 at j = 3117: u = 0 + 3117*2 = 6234, B = 3590866, arrivals 152/68. -/
theorem cell0_arrivals :
    iter 152 3590866 = 1 ∧ iter 68 32317793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3590866 ↔ P 32317793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 151, value 2. -/
theorem cell0_meet : iter 151 3590866 = iter 151 32317793 := by
  decide +kernel
/-- Cell 1 at j = 3117: u = 1 + 3117*4 = 12469, B = 7182226, arrivals 153/148. -/
theorem cell1_arrivals :
    iter 153 7182226 = 1 ∧ iter 148 64640033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7182226 ↔ P 64640033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7182226 ≠ iter k 64640033 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3117: u = 7 + 3117*8 = 24943, B = 14367250, arrivals 108/154. -/
theorem cell2_arrivals :
    iter 108 14367250 = 1 ∧ iter 154 129305249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14367250 ↔ P 129305249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 14367250 = iter 153 129305249 := by
  decide +kernel
/-- Cell 3 at j = 3117: u = 11 + 3117*16 = 49883, B = 28732690, arrivals 193/98. -/
theorem cell3_arrivals :
    iter 193 28732690 = 1 ∧ iter 98 258594209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28732690 ↔ P 258594209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28732690 ≠ iter k 258594209 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3117: u = 19 + 3117*32 = 99763, B = 57463570, arrivals 156/175. -/
theorem cell4_arrivals :
    iter 156 57463570 = 1 ∧ iter 175 517172129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57463570 ↔ P 517172129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57463570 ≠ iter k 517172129 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3117: u = 3 + 3117*64 = 199491, B = 114906898, arrivals 152/157. -/
theorem cell5_arrivals :
    iter 152 114906898 = 1 ∧ iter 157 1034162081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114906898 ↔ P 1034162081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 114906898 ≠ iter k 1034162081 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3117: u = 99 + 3117*128 = 399075, B = 229867282, arrivals 196/196. -/
theorem cell6_arrivals :
    iter 196 229867282 = 1 ∧ iter 196 2068805537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229867282 ↔ P 2068805537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 107, value 2225. -/
theorem cell6_meet : iter 107 229867282 = iter 107 2068805537 := by
  decide +kernel
/-- Cell 7 at j = 3117: u = 35 + 3117*256 = 797987, B = 459640594, arrivals 159/178. -/
theorem cell7_arrivals :
    iter 159 459640594 = 1 ∧ iter 178 4136765345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459640594 ↔ P 4136765345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 459640594 ≠ iter k 4136765345 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3117: u = 419 + 3117*512 = 1596323, B = 919482130, arrivals 103/187. -/
theorem cell8_arrivals :
    iter 103 919482130 = 1 ∧ iter 187 8275339169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 919482130 ↔ P 8275339169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 186, value 2. -/
theorem cell8_meet : iter 186 919482130 = iter 186 8275339169 := by
  decide +kernel
/-- Cell 9 at j = 3117: u = 675 + 3117*1024 = 3192483, B = 1838870290, arrivals 96/180. -/
theorem cell9_arrivals :
    iter 96 1838870290 = 1 ∧ iter 180 16549832609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1838870290 ↔ P 16549832609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 179, value 2. -/
theorem cell9_meet : iter 179 1838870290 = iter 179 16549832609 := by
  decide +kernel
/-- Cell 10 at j = 3117: u = 163 + 3117*2048 = 6383779, B = 3677056786, arrivals 105/181. -/
theorem cell10_arrivals :
    iter 105 3677056786 = 1 ∧ iter 181 33093511073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3677056786 ↔ P 33093511073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 180, value 2. -/
theorem cell10_meet : iter 180 3677056786 = iter 180 33093511073 := by
  decide +kernel
/-- Cell 11 at j = 3117: u = 1187 + 3117*4096 = 12768419, B = 7354609426, arrivals 182/220. -/
theorem cell11_arrivals :
    iter 182 7354609426 = 1 ∧ iter 220 66191484833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7354609426 ↔ P 66191484833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 219, value 2. -/
theorem cell11_meet : iter 219 7354609426 = iter 219 66191484833 := by
  decide +kernel
/-- Cell 12 at j = 3117: u = 7331 + 3117*8192 = 25541795, B = 14712074002, arrivals 107/183. -/
theorem cell12_arrivals :
    iter 107 14712074002 = 1 ∧ iter 183 132408666017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14712074002 ↔ P 132408666017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 182, value 2. -/
theorem cell12_meet : iter 182 14712074002 = iter 182 132408666017 := by
  decide +kernel
/-- Cell 13 at j = 3117: u = 3235 + 3117*16384 = 51072163, B = 29417565970, arrivals 184/184. -/
theorem cell13_arrivals :
    iter 184 29417565970 = 1 ∧ iter 184 264758093729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29417565970 ↔ P 264758093729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 67, value 269280389. -/
theorem cell13_meet : iter 67 29417565970 = iter 67 264758093729 := by
  decide +kernel
/-- Cell 14 at j = 3117: u = 11427 + 3117*32768 = 102149283, B = 58837987090, arrivals 231/147. -/
theorem cell14_arrivals :
    iter 231 58837987090 = 1 ∧ iter 147 529541883809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58837987090 ↔ P 529541883809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 230, value 2. -/
theorem cell14_meet : iter 230 58837987090 = iter 230 529541883809 := by
  decide +kernel
/-- Cell 16 at j = 3117: u = 27811 + 3117*131072 = 408579235, B = 235341639442, arrivals 187/187. -/
theorem cell16_arrivals :
    iter 187 235341639442 = 1 ∧ iter 187 2118074754977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235341639442 ↔ P 2118074754977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 121, value 47. -/
theorem cell16_meet : iter 121 235341639442 = iter 121 2118074754977 := by
  decide +kernel
/-- Cell 17 at j = 3117: u = 224419 + 3117*262144 = 817327267, B = 470780505874, arrivals 207/188. -/
theorem cell17_arrivals :
    iter 207 470780505874 = 1 ∧ iter 188 4237024552865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470780505874 ↔ P 4237024552865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 470780505874 ≠ iter k 4237024552865 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3117: u = 93347 + 3117*524288 = 1634299043, B = 941356248850, arrivals 189/265. -/
theorem cell18_arrivals :
    iter 189 941356248850 = 1 ∧ iter 265 8472206239649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 941356248850 ↔ P 8472206239649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 264, value 2. -/
theorem cell18_meet : iter 264 941356248850 = iter 264 8472206239649 := by
  decide +kernel
/-- Cell 28 at j = 3117: u = 409824419 + 3117*452984832 = 1412363545763, B = 813521402359570, arrivals 175/370. -/
theorem cell28_arrivals :
    iter 175 813521402359570 = 1 ∧ iter 370 7321692621236129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 813521402359570 ↔ P 7321692621236129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 813521402359570 ≠ iter k 7321692621236129 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3117: [1, 3, 4, 5, 7, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7182226 ≠ iter k 64640033 ∧
    iter k 28732690 ≠ iter k 258594209 ∧
    iter k 57463570 ≠ iter k 517172129 ∧
    iter k 114906898 ≠ iter k 1034162081 ∧
    iter k 459640594 ≠ iter k 4136765345 ∧
    iter k 470780505874 ≠ iter k 4237024552865 ∧
    iter k 813521402359570 ≠ iter k 7321692621236129 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3117

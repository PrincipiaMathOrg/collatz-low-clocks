set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2526.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2526, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2526 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2526.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2526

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










/-- Cell 0 at j = 2526: u = 0 + 2526*2 = 5052, B = 2910034, arrivals 139/139. -/
theorem cell0_arrivals :
    iter 139 2910034 = 1 ∧ iter 139 26190305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2910034 ↔ P 26190305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 43, value 10388. -/
theorem cell0_meet : iter 43 2910034 = iter 43 26190305 := by
  decide +kernel
/-- Cell 1 at j = 2526: u = 1 + 2526*4 = 10105, B = 5820562, arrivals 75/75. -/
theorem cell1_arrivals :
    iter 75 5820562 = 1 ∧ iter 75 52385057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5820562 ↔ P 52385057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 45, value 140168. -/
theorem cell1_meet : iter 45 5820562 = iter 45 52385057 := by
  decide +kernel
/-- Cell 2 at j = 2526: u = 7 + 2526*8 = 20215, B = 11643922, arrivals 57/179. -/
theorem cell2_arrivals :
    iter 57 11643922 = 1 ∧ iter 179 104795297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11643922 ↔ P 104795297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 178, value 2. -/
theorem cell2_meet : iter 178 11643922 = iter 178 104795297 := by
  decide +kernel
/-- Cell 3 at j = 2526: u = 11 + 2526*16 = 40427, B = 23286034, arrivals 180/142. -/
theorem cell3_arrivals :
    iter 180 23286034 = 1 ∧ iter 142 209574305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23286034 ↔ P 209574305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 179, value 2. -/
theorem cell3_meet : iter 179 23286034 = iter 179 209574305 := by
  decide +kernel
/-- Cell 4 at j = 2526: u = 19 + 2526*32 = 80851, B = 46570258, arrivals 97/97. -/
theorem cell4_arrivals :
    iter 97 46570258 = 1 ∧ iter 97 419132321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46570258 ↔ P 419132321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 46, value 186914. -/
theorem cell4_meet : iter 46 46570258 = iter 46 419132321 := by
  decide +kernel
/-- Cell 5 at j = 2526: u = 3 + 2526*64 = 161667, B = 93120274, arrivals 144/144. -/
theorem cell5_arrivals :
    iter 144 93120274 = 1 ∧ iter 144 838082465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93120274 ↔ P 838082465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 3932948. -/
theorem cell5_meet : iter 22 93120274 = iter 22 838082465 := by
  decide +kernel
/-- Cell 6 at j = 2526: u = 99 + 2526*128 = 323427, B = 186294034, arrivals 145/121. -/
theorem cell6_arrivals :
    iter 145 186294034 = 1 ∧ iter 121 1676646305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186294034 ↔ P 1676646305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 144, value 2. -/
theorem cell6_meet : iter 144 186294034 = iter 144 1676646305 := by
  decide +kernel
/-- Cell 7 at j = 2526: u = 35 + 2526*256 = 646691, B = 372494098, arrivals 184/146. -/
theorem cell7_arrivals :
    iter 184 372494098 = 1 ∧ iter 146 3352446881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372494098 ↔ P 3352446881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 183, value 2. -/
theorem cell7_meet : iter 183 372494098 = iter 183 3352446881 := by
  decide +kernel
/-- Cell 8 at j = 2526: u = 419 + 2526*512 = 1293731, B = 745189138, arrivals 109/109. -/
theorem cell8_arrivals :
    iter 109 745189138 = 1 ∧ iter 109 6706702241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 745189138 ↔ P 6706702241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 83928440. -/
theorem cell8_meet : iter 19 745189138 = iter 19 6706702241 := by
  decide +kernel
/-- Cell 9 at j = 2526: u = 675 + 2526*1024 = 2587299, B = 1490284306, arrivals 194/156. -/
theorem cell9_arrivals :
    iter 194 1490284306 = 1 ∧ iter 156 13412558753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1490284306 ↔ P 13412558753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 193, value 2. -/
theorem cell9_meet : iter 193 1490284306 = iter 193 13412558753 := by
  decide +kernel
/-- Cell 10 at j = 2526: u = 163 + 2526*2048 = 5173411, B = 2979884818, arrivals 187/279. -/
theorem cell10_arrivals :
    iter 187 2979884818 = 1 ∧ iter 279 26818963361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2979884818 ↔ P 26818963361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 278, value 2. -/
theorem cell10_meet : iter 278 2979884818 = iter 278 26818963361 := by
  decide +kernel
/-- Cell 11 at j = 2526: u = 1187 + 2526*4096 = 10347683, B = 5960265490, arrivals 85/158. -/
theorem cell11_arrivals :
    iter 85 5960265490 = 1 ∧ iter 158 53642389409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5960265490 ↔ P 53642389409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5960265490 ≠ iter k 53642389409 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2526: u = 7331 + 2526*8192 = 20700323, B = 11923386130, arrivals 208/208. -/
theorem cell12_arrivals :
    iter 208 11923386130 = 1 ∧ iter 208 107310475169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11923386130 ↔ P 107310475169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 40, value 12603863. -/
theorem cell12_meet : iter 40 11923386130 = iter 40 107310475169 := by
  decide +kernel
/-- Cell 13 at j = 2526: u = 3235 + 2526*16384 = 41389219, B = 23840190226, arrivals 236/236. -/
theorem cell13_arrivals :
    iter 236 23840190226 = 1 ∧ iter 236 214561712033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23840190226 ↔ P 214561712033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 137, value 83234. -/
theorem cell13_meet : iter 137 23840190226 = iter 137 214561712033 := by
  decide +kernel
/-- Cell 14 at j = 2526: u = 11427 + 2526*32768 = 82783395, B = 47683235602, arrivals 129/145. -/
theorem cell14_arrivals :
    iter 129 47683235602 = 1 ∧ iter 145 429149120417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47683235602 ↔ P 429149120417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 144, value 2. -/
theorem cell14_meet : iter 144 47683235602 = iter 144 429149120417 := by
  decide +kernel
/-- Cell 16 at j = 2526: u = 27811 + 2526*131072 = 331115683, B = 190722633490, arrivals 193/220. -/
theorem cell16_arrivals :
    iter 193 190722633490 = 1 ∧ iter 220 1716503701409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190722633490 ↔ P 1716503701409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 190722633490 ≠ iter k 1716503701409 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2526: u = 224419 + 2526*262144 = 662400163, B = 381542493970, arrivals 156/216. -/
theorem cell17_arrivals :
    iter 156 381542493970 = 1 ∧ iter 216 3433882445729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381542493970 ↔ P 3433882445729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 215, value 2. -/
theorem cell17_meet : iter 215 381542493970 = iter 215 3433882445729 := by
  decide +kernel
/-- Cell 18 at j = 2526: u = 93347 + 2526*524288 = 1324444835, B = 762880225042, arrivals 165/260. -/
theorem cell18_arrivals :
    iter 165 762880225042 = 1 ∧ iter 260 6865922025377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 762880225042 ↔ P 6865922025377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 762880225042 ≠ iter k 6865922025377 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2526: u = 409824419 + 2526*452984832 = 1144649510051, B = 659318117789458, arrivals 322/292. -/
theorem cell28_arrivals :
    iter 322 659318117789458 = 1 ∧ iter 292 5933863060105121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 659318117789458 ↔ P 5933863060105121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 321, value 2. -/
theorem cell28_meet : iter 321 659318117789458 = iter 321 5933863060105121 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2526: [11, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5960265490 ≠ iter k 53642389409 ∧
    iter k 190722633490 ≠ iter k 1716503701409 ∧
    iter k 762880225042 ≠ iter k 6865922025377 :=
  ⟨cell11_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2526

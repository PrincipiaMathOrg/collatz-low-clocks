set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 16384.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 16384, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 16384 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 16384.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ16384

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










/-- Cell 0 at j = 16384: u = 0 + 16384*2 = 32768, B = 18874450, arrivals 110/121. -/
theorem cell0_arrivals :
    iter 110 18874450 = 1 ∧ iter 121 169870049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18874450 ↔ P 169870049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 18874450 ≠ iter k 169870049 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 16384: u = 1 + 16384*4 = 65537, B = 37749394, arrivals 111/149. -/
theorem cell1_arrivals :
    iter 111 37749394 = 1 ∧ iter 149 339744545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37749394 ↔ P 339744545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 148, value 2. -/
theorem cell1_meet : iter 148 37749394 = iter 148 339744545 := by
  decide +kernel
/-- Cell 2 at j = 16384: u = 7 + 16384*8 = 131079, B = 75501586, arrivals 74/123. -/
theorem cell2_arrivals :
    iter 74 75501586 = 1 ∧ iter 123 679514273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75501586 ↔ P 679514273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 75501586 ≠ iter k 679514273 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 16384: u = 11 + 16384*16 = 262155, B = 151001362, arrivals 113/151. -/
theorem cell3_arrivals :
    iter 113 151001362 = 1 ∧ iter 151 1359012257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151001362 ↔ P 1359012257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 150, value 2. -/
theorem cell3_meet : iter 150 151001362 = iter 150 1359012257 := by
  decide +kernel
/-- Cell 4 at j = 16384: u = 19 + 16384*32 = 524307, B = 302000914, arrivals 244/301. -/
theorem cell4_arrivals :
    iter 244 302000914 = 1 ∧ iter 301 2718008225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302000914 ↔ P 2718008225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 302000914 ≠ iter k 2718008225 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 16384: u = 3 + 16384*64 = 1048579, B = 603981586, arrivals 153/115. -/
theorem cell5_arrivals :
    iter 153 603981586 = 1 ∧ iter 115 5435834273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603981586 ↔ P 5435834273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 152, value 2. -/
theorem cell5_meet : iter 152 603981586 = iter 152 5435834273 := by
  decide +kernel
/-- Cell 6 at j = 16384: u = 99 + 16384*128 = 2097251, B = 1208016658, arrivals 116/303. -/
theorem cell6_arrivals :
    iter 116 1208016658 = 1 ∧ iter 303 10872149921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1208016658 ↔ P 10872149921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 1208016658 ≠ iter k 10872149921 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 16384: u = 35 + 16384*256 = 4194339, B = 2415939346, arrivals 163/163. -/
theorem cell7_arrivals :
    iter 163 2415939346 = 1 ∧ iter 163 21743454113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2415939346 ↔ P 21743454113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 241866731. -/
theorem cell7_meet : iter 16 2415939346 = iter 16 21743454113 := by
  decide +kernel
/-- Cell 8 at j = 16384: u = 419 + 16384*512 = 8389027, B = 4832079634, arrivals 156/156. -/
theorem cell8_arrivals :
    iter 156 4832079634 = 1 ∧ iter 156 43488716705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4832079634 ↔ P 43488716705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 362815184. -/
theorem cell8_meet : iter 18 4832079634 = iter 18 43488716705 := by
  decide +kernel
/-- Cell 9 at j = 16384: u = 675 + 16384*1024 = 16777891, B = 9664065298, arrivals 119/268. -/
theorem cell9_arrivals :
    iter 119 9664065298 = 1 ∧ iter 268 86976587681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9664065298 ↔ P 86976587681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 9664065298 ≠ iter k 86976587681 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 16384: u = 163 + 16384*2048 = 33554595, B = 19327446802, arrivals 101/185. -/
theorem cell10_arrivals :
    iter 101 19327446802 = 1 ∧ iter 185 173947021217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19327446802 ↔ P 173947021217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 184, value 2. -/
theorem cell10_meet : iter 184 19327446802 = iter 184 173947021217 := by
  decide +kernel
/-- Cell 11 at j = 16384: u = 1187 + 16384*4096 = 67110051, B = 38655389458, arrivals 102/159. -/
theorem cell11_arrivals :
    iter 102 38655389458 = 1 ∧ iter 159 347898505121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38655389458 ↔ P 347898505121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 38655389458 ≠ iter k 347898505121 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 16384: u = 7331 + 16384*8192 = 134225059, B = 77313634066, arrivals 133/198. -/
theorem cell12_arrivals :
    iter 133 77313634066 = 1 ∧ iter 198 695822706593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77313634066 ↔ P 695822706593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 77313634066 ≠ iter k 695822706593 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 16384: u = 3235 + 16384*16384 = 268438691, B = 154620686098, arrivals 104/104. -/
theorem cell13_arrivals :
    iter 104 154620686098 = 1 ∧ iter 104 1391586174881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154620686098 ↔ P 1391586174881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 42, value 367751225. -/
theorem cell13_meet : iter 42 154620686098 = iter 42 1391586174881 := by
  decide +kernel
/-- Cell 14 at j = 16384: u = 11427 + 16384*32768 = 536882339, B = 309244227346, arrivals 189/135. -/
theorem cell14_arrivals :
    iter 189 309244227346 = 1 ∧ iter 135 2783198046113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309244227346 ↔ P 2783198046113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 188, value 2. -/
theorem cell14_meet : iter 188 309244227346 = iter 188 2783198046113 := by
  decide +kernel
/-- Cell 16 at j = 16384: u = 27811 + 16384*131072 = 2147511459, B = 1236966600466, arrivals 134/286. -/
theorem cell16_arrivals :
    iter 134 1236966600466 = 1 ∧ iter 286 11132699404193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1236966600466 ↔ P 11132699404193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 285, value 2. -/
theorem cell16_meet : iter 285 1236966600466 = iter 285 11132699404193 := by
  decide +kernel
/-- Cell 17 at j = 16384: u = 224419 + 16384*262144 = 4295191715, B = 2474030427922, arrivals 192/184. -/
theorem cell17_arrivals :
    iter 192 2474030427922 = 1 ∧ iter 184 22266273851297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2474030427922 ↔ P 22266273851297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 191, value 2. -/
theorem cell17_meet : iter 191 2474030427922 = iter 191 22266273851297 := by
  decide +kernel
/-- Cell 18 at j = 16384: u = 93347 + 16384*524288 = 8590027939, B = 4947856092946, arrivals 223/174. -/
theorem cell18_arrivals :
    iter 223 4947856092946 = 1 ∧ iter 174 44530704836513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4947856092946 ↔ P 44530704836513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 4947856092946 ≠ iter k 44530704836513 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 16384: u = 409824419 + 16384*452984832 = 7422113311907, B = 4275137267658514, arrivals 301/301. -/
theorem cell28_arrivals :
    iter 301 4275137267658514 = 1 ∧ iter 301 38476235408926625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4275137267658514 ↔ P 38476235408926625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 118, value 20198639. -/
theorem cell28_meet : iter 118 4275137267658514 = iter 118 38476235408926625 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 16384: [0, 2, 4, 6, 9, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18874450 ≠ iter k 169870049 ∧
    iter k 75501586 ≠ iter k 679514273 ∧
    iter k 302000914 ≠ iter k 2718008225 ∧
    iter k 1208016658 ≠ iter k 10872149921 ∧
    iter k 9664065298 ≠ iter k 86976587681 ∧
    iter k 38655389458 ≠ iter k 347898505121 ∧
    iter k 77313634066 ≠ iter k 695822706593 ∧
    iter k 4947856092946 ≠ iter k 44530704836513 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ16384

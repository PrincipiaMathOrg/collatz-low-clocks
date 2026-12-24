set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1610.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1610, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1610 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1610.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1610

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










/-- Cell 0 at j = 1610: u = 0 + 1610*2 = 3220, B = 1854802, arrivals 159/159. -/
theorem cell0_arrivals :
    iter 159 1854802 = 1 ∧ iter 159 16693217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1854802 ↔ P 16693217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 59, value 482942. -/
theorem cell0_meet : iter 59 1854802 = iter 59 16693217 := by
  decide +kernel
/-- Cell 1 at j = 1610: u = 1 + 1610*4 = 6441, B = 3710098, arrivals 152/152. -/
theorem cell1_arrivals :
    iter 152 3710098 = 1 ∧ iter 152 33390881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3710098 ↔ P 33390881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 28, value 66107. -/
theorem cell1_meet : iter 28 3710098 = iter 28 33390881 := by
  decide +kernel
/-- Cell 2 at j = 1610: u = 7 + 1610*8 = 12887, B = 7422994, arrivals 115/142. -/
theorem cell2_arrivals :
    iter 115 7422994 = 1 ∧ iter 142 66806945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7422994 ↔ P 66806945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7422994 ≠ iter k 66806945 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1610: u = 11 + 1610*16 = 25771, B = 14844178, arrivals 124/200. -/
theorem cell3_arrivals :
    iter 124 14844178 = 1 ∧ iter 200 133597601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14844178 ↔ P 133597601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 199, value 2. -/
theorem cell3_meet : iter 199 14844178 = iter 199 133597601 := by
  decide +kernel
/-- Cell 4 at j = 1610: u = 19 + 1610*32 = 51539, B = 29686546, arrivals 155/144. -/
theorem cell4_arrivals :
    iter 155 29686546 = 1 ∧ iter 144 267178913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29686546 ↔ P 267178913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 29686546 ≠ iter k 267178913 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1610: u = 3 + 1610*64 = 103043, B = 59352850, arrivals 80/164. -/
theorem cell5_arrivals :
    iter 80 59352850 = 1 ∧ iter 164 534175649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59352850 ↔ P 534175649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 163, value 2. -/
theorem cell5_meet : iter 163 59352850 = iter 163 534175649 := by
  decide +kernel
/-- Cell 6 at j = 1610: u = 99 + 1610*128 = 206179, B = 118759186, arrivals 127/130. -/
theorem cell6_arrivals :
    iter 127 118759186 = 1 ∧ iter 130 1068832673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118759186 ↔ P 1068832673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 118759186 ≠ iter k 1068832673 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1610: u = 35 + 1610*256 = 412195, B = 237424402, arrivals 147/147. -/
theorem cell7_arrivals :
    iter 147 237424402 = 1 ∧ iter 147 2136819617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237424402 ↔ P 2136819617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 83, value 24176. -/
theorem cell7_meet : iter 83 237424402 = iter 83 2136819617 := by
  decide +kernel
/-- Cell 8 at j = 1610: u = 419 + 1610*512 = 824739, B = 475049746, arrivals 83/205. -/
theorem cell8_arrivals :
    iter 83 475049746 = 1 ∧ iter 205 4275447713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475049746 ↔ P 4275447713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 204, value 2. -/
theorem cell8_meet : iter 204 475049746 = iter 204 4275447713 := by
  decide +kernel
/-- Cell 9 at j = 1610: u = 675 + 1610*1024 = 1649315, B = 950005522, arrivals 149/133. -/
theorem cell9_arrivals :
    iter 149 950005522 = 1 ∧ iter 133 8550049697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 950005522 ↔ P 8550049697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 148, value 2. -/
theorem cell9_meet : iter 148 950005522 = iter 148 8550049697 := by
  decide +kernel
/-- Cell 10 at j = 1610: u = 163 + 1610*2048 = 3297443, B = 1899327250, arrivals 85/226. -/
theorem cell10_arrivals :
    iter 85 1899327250 = 1 ∧ iter 226 17093945249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1899327250 ↔ P 17093945249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1899327250 ≠ iter k 17093945249 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1610: u = 1187 + 1610*4096 = 6595747, B = 3799150354, arrivals 170/189. -/
theorem cell11_arrivals :
    iter 170 3799150354 = 1 ∧ iter 189 34192353185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3799150354 ↔ P 34192353185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3799150354 ≠ iter k 34192353185 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1610: u = 7331 + 1610*8192 = 13196451, B = 7601155858, arrivals 152/152. -/
theorem cell12_arrivals :
    iter 152 7601155858 = 1 ∧ iter 152 68410402721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7601155858 ↔ P 68410402721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 82, value 57332. -/
theorem cell12_meet : iter 82 7601155858 = iter 82 68410402721 := by
  decide +kernel
/-- Cell 13 at j = 1610: u = 3235 + 1610*16384 = 26381475, B = 15195729682, arrivals 126/153. -/
theorem cell13_arrivals :
    iter 126 15195729682 = 1 ∧ iter 153 136761567137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15195729682 ↔ P 136761567137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15195729682 ≠ iter k 136761567137 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1610: u = 11427 + 1610*32768 = 52767907, B = 30394314514, arrivals 230/219. -/
theorem cell14_arrivals :
    iter 230 30394314514 = 1 ∧ iter 219 273548830625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30394314514 ↔ P 273548830625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 30394314514 ≠ iter k 273548830625 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1610: u = 27811 + 1610*131072 = 211053731, B = 121566949138, arrivals 148/148. -/
theorem cell16_arrivals :
    iter 148 121566949138 = 1 ∧ iter 148 1094102542241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121566949138 ↔ P 1094102542241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 96378641. -/
theorem cell16_meet : iter 42 121566949138 = iter 42 1094102542241 := by
  decide +kernel
/-- Cell 17 at j = 1610: u = 224419 + 1610*262144 = 422276259, B = 243231125266, arrivals 157/336. -/
theorem cell17_arrivals :
    iter 157 243231125266 = 1 ∧ iter 336 2189080127393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243231125266 ↔ P 2189080127393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 243231125266 ≠ iter k 2189080127393 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1610: u = 93347 + 1610*524288 = 844197027, B = 486257487634, arrivals 93/150. -/
theorem cell18_arrivals :
    iter 93 486257487634 = 1 ∧ iter 150 4376317388705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486257487634 ↔ P 4376317388705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 486257487634 ≠ iter k 4376317388705 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1610: u = 409824419 + 1610*452984832 = 729715403939, B = 420316072668946, arrivals 155/155. -/
theorem cell28_arrivals :
    iter 155 420316072668946 = 1 ∧ iter 155 3782844654020513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420316072668946 ↔ P 3782844654020513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 116, value 32690. -/
theorem cell28_meet : iter 116 420316072668946 = iter 116 3782844654020513 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1610: [2, 4, 6, 10, 11, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7422994 ≠ iter k 66806945 ∧
    iter k 29686546 ≠ iter k 267178913 ∧
    iter k 118759186 ≠ iter k 1068832673 ∧
    iter k 1899327250 ≠ iter k 17093945249 ∧
    iter k 3799150354 ≠ iter k 34192353185 ∧
    iter k 15195729682 ≠ iter k 136761567137 ∧
    iter k 30394314514 ≠ iter k 273548830625 ∧
    iter k 243231125266 ≠ iter k 2189080127393 ∧
    iter k 486257487634 ≠ iter k 4376317388705 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1610

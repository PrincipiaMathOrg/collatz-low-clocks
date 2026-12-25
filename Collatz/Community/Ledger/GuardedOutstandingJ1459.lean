set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1459.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1459, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1459 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1459.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1459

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










/-- Cell 0 at j = 1459: u = 0 + 1459*2 = 2918, B = 1680850, arrivals 97/78. -/
theorem cell0_arrivals :
    iter 97 1680850 = 1 ∧ iter 78 15127649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1680850 ↔ P 15127649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1680850 ≠ iter k 15127649 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1459: u = 1 + 1459*4 = 5837, B = 3362194, arrivals 60/79. -/
theorem cell1_arrivals :
    iter 60 3362194 = 1 ∧ iter 79 30259745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3362194 ↔ P 30259745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3362194 ≠ iter k 30259745 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1459: u = 7 + 1459*8 = 11679, B = 6727186, arrivals 202/137. -/
theorem cell2_arrivals :
    iter 202 6727186 = 1 ∧ iter 137 60544673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6727186 ↔ P 60544673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6727186 ≠ iter k 60544673 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1459: u = 11 + 1459*16 = 23355, B = 13452562, arrivals 165/184. -/
theorem cell3_arrivals :
    iter 165 13452562 = 1 ∧ iter 184 121073057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13452562 ↔ P 121073057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13452562 ≠ iter k 121073057 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1459: u = 19 + 1459*32 = 46707, B = 26903314, arrivals 166/166. -/
theorem cell4_arrivals :
    iter 166 26903314 = 1 ∧ iter 166 242129825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26903314 ↔ P 242129825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 70, value 3422. -/
theorem cell4_meet : iter 70 26903314 = iter 70 242129825 := by
  decide +kernel
/-- Cell 5 at j = 1459: u = 3 + 1459*64 = 93379, B = 53786386, arrivals 102/167. -/
theorem cell5_arrivals :
    iter 102 53786386 = 1 ∧ iter 167 484077473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53786386 ↔ P 484077473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 53786386 ≠ iter k 484077473 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1459: u = 99 + 1459*128 = 186851, B = 107626258, arrivals 111/168. -/
theorem cell6_arrivals :
    iter 111 107626258 = 1 ∧ iter 168 968636321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107626258 ↔ P 968636321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 107626258 ≠ iter k 968636321 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1459: u = 35 + 1459*256 = 373539, B = 215158546, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 215158546 = 1 ∧ iter 142 1936426913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215158546 ↔ P 1936426913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 72698006. -/
theorem cell7_meet : iter 19 215158546 = iter 19 1936426913 := by
  decide +kernel
/-- Cell 8 at j = 1459: u = 419 + 1459*512 = 747427, B = 430518034, arrivals 170/235. -/
theorem cell8_arrivals :
    iter 170 430518034 = 1 ∧ iter 235 3874662305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430518034 ↔ P 3874662305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 430518034 ≠ iter k 3874662305 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1459: u = 675 + 1459*1024 = 1494691, B = 860942098, arrivals 144/209. -/
theorem cell9_arrivals :
    iter 144 860942098 = 1 ∧ iter 209 7748478881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 860942098 ↔ P 7748478881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 860942098 ≠ iter k 7748478881 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1459: u = 163 + 1459*2048 = 2988195, B = 1721200402, arrivals 88/118. -/
theorem cell10_arrivals :
    iter 88 1721200402 = 1 ∧ iter 118 15490803617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1721200402 ↔ P 15490803617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 117, value 2. -/
theorem cell10_meet : iter 117 1721200402 = iter 117 15490803617 := by
  decide +kernel
/-- Cell 11 at j = 1459: u = 1187 + 1459*4096 = 5977251, B = 3442896658, arrivals 173/173. -/
theorem cell11_arrivals :
    iter 173 3442896658 = 1 ∧ iter 173 30986069921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3442896658 ↔ P 30986069921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 98, value 290. -/
theorem cell11_meet : iter 98 3442896658 = iter 98 30986069921 := by
  decide +kernel
/-- Cell 12 at j = 1459: u = 7331 + 1459*8192 = 11959459, B = 6888648466, arrivals 212/212. -/
theorem cell12_arrivals :
    iter 212 6888648466 = 1 ∧ iter 212 61997836193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6888648466 ↔ P 61997836193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 123, value 2225. -/
theorem cell12_meet : iter 123 6888648466 = iter 123 61997836193 := by
  decide +kernel
/-- Cell 13 at j = 1459: u = 3235 + 1459*16384 = 23907491, B = 13770714898, arrivals 148/121. -/
theorem cell13_arrivals :
    iter 148 13770714898 = 1 ∧ iter 121 123936434081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13770714898 ↔ P 123936434081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13770714898 ≠ iter k 123936434081 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1459: u = 11427 + 1459*32768 = 47819939, B = 27544284946, arrivals 157/241. -/
theorem cell14_arrivals :
    iter 157 27544284946 = 1 ∧ iter 241 247898564513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27544284946 ↔ P 247898564513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 240, value 2. -/
theorem cell14_meet : iter 240 27544284946 = iter 240 247898564513 := by
  decide +kernel
/-- Cell 16 at j = 1459: u = 27811 + 1459*131072 = 191261859, B = 110166830866, arrivals 159/159. -/
theorem cell16_arrivals :
    iter 159 110166830866 = 1 ∧ iter 159 991501477793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110166830866 ↔ P 991501477793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 1656236423. -/
theorem cell16_meet : iter 33 110166830866 = iter 33 991501477793 := by
  decide +kernel
/-- Cell 17 at j = 1459: u = 224419 + 1459*262144 = 382692515, B = 220430888722, arrivals 217/198. -/
theorem cell17_arrivals :
    iter 217 220430888722 = 1 ∧ iter 198 1983877998497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220430888722 ↔ P 1983877998497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 220430888722 ≠ iter k 1983877998497 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1459: u = 93347 + 1459*524288 = 765029539, B = 440657014546, arrivals 126/126. -/
theorem cell18_arrivals :
    iter 126 440657014546 = 1 ∧ iter 126 3965913130913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440657014546 ↔ P 3965913130913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 77, value 16211. -/
theorem cell18_meet : iter 77 440657014546 = iter 77 3965913130913 := by
  decide +kernel
/-- Cell 28 at j = 1459: u = 409824419 + 1459*452984832 = 661314694307, B = 380917263920914, arrivals 212/223. -/
theorem cell28_arrivals :
    iter 212 380917263920914 = 1 ∧ iter 223 3428255375288225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380917263920914 ↔ P 3428255375288225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 380917263920914 ≠ iter k 3428255375288225 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 1459: [0, 1, 2, 3, 5, 6, 8, 9, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1680850 ≠ iter k 15127649 ∧
    iter k 3362194 ≠ iter k 30259745 ∧
    iter k 6727186 ≠ iter k 60544673 ∧
    iter k 13452562 ≠ iter k 121073057 ∧
    iter k 53786386 ≠ iter k 484077473 ∧
    iter k 107626258 ≠ iter k 968636321 ∧
    iter k 430518034 ≠ iter k 3874662305 ∧
    iter k 860942098 ≠ iter k 7748478881 ∧
    iter k 13770714898 ≠ iter k 123936434081 ∧
    iter k 220430888722 ≠ iter k 1983877998497 ∧
    iter k 380917263920914 ≠ iter k 3428255375288225 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1459

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1209.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1209, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1209 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1209.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1209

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










/-- Cell 0 at j = 1209: u = 0 + 1209*2 = 2418, B = 1392850, arrivals 111/141. -/
theorem cell0_arrivals :
    iter 111 1392850 = 1 ∧ iter 141 12535649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1392850 ↔ P 12535649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 140, value 2. -/
theorem cell0_meet : iter 140 1392850 = iter 140 12535649 := by
  decide +kernel
/-- Cell 1 at j = 1209: u = 1 + 1209*4 = 4837, B = 2786194, arrivals 93/131. -/
theorem cell1_arrivals :
    iter 93 2786194 = 1 ∧ iter 131 25075745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2786194 ↔ P 25075745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 2786194 = iter 130 25075745 := by
  decide +kernel
/-- Cell 2 at j = 1209: u = 7 + 1209*8 = 9679, B = 5575186, arrivals 94/94. -/
theorem cell2_arrivals :
    iter 94 5575186 = 1 ∧ iter 94 50176673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5575186 ↔ P 50176673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 64, value 5042. -/
theorem cell2_meet : iter 64 5575186 = iter 64 50176673 := by
  decide +kernel
/-- Cell 3 at j = 1209: u = 11 + 1209*16 = 19355, B = 11148562, arrivals 95/95. -/
theorem cell3_arrivals :
    iter 95 11148562 = 1 ∧ iter 95 100337057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11148562 ↔ P 100337057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 2011277. -/
theorem cell3_meet : iter 31 11148562 = iter 31 100337057 := by
  decide +kernel
/-- Cell 4 at j = 1209: u = 19 + 1209*32 = 38707, B = 22295314, arrivals 145/142. -/
theorem cell4_arrivals :
    iter 145 22295314 = 1 ∧ iter 142 200657825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22295314 ↔ P 200657825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 22295314 ≠ iter k 200657825 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1209: u = 3 + 1209*64 = 77379, B = 44570386, arrivals 192/181. -/
theorem cell5_arrivals :
    iter 192 44570386 = 1 ∧ iter 181 401133473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44570386 ↔ P 401133473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 44570386 ≠ iter k 401133473 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1209: u = 99 + 1209*128 = 154851, B = 89194258, arrivals 128/128. -/
theorem cell6_arrivals :
    iter 128 89194258 = 1 ∧ iter 128 802748321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89194258 ↔ P 802748321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 10045685. -/
theorem cell6_meet : iter 19 89194258 = iter 19 802748321 := by
  decide +kernel
/-- Cell 7 at j = 1209: u = 35 + 1209*256 = 309539, B = 178294546, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 178294546 = 1 ∧ iter 126 1604650913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178294546 ↔ P 1604650913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 26774381. -/
theorem cell7_meet : iter 17 178294546 = iter 17 1604650913 := by
  decide +kernel
/-- Cell 8 at j = 1209: u = 419 + 1209*512 = 619427, B = 356790034, arrivals 100/111. -/
theorem cell8_arrivals :
    iter 100 356790034 = 1 ∧ iter 111 3211110305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356790034 ↔ P 3211110305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 356790034 ≠ iter k 3211110305 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1209: u = 675 + 1209*1024 = 1238691, B = 713486098, arrivals 139/128. -/
theorem cell9_arrivals :
    iter 139 713486098 = 1 ∧ iter 128 6421374881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 713486098 ↔ P 6421374881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 713486098 ≠ iter k 6421374881 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1209: u = 163 + 1209*2048 = 2476195, B = 1426288402, arrivals 102/159. -/
theorem cell10_arrivals :
    iter 102 1426288402 = 1 ∧ iter 159 12836595617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1426288402 ↔ P 12836595617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1426288402 ≠ iter k 12836595617 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1209: u = 1187 + 1209*4096 = 4953251, B = 2853072658, arrivals 187/160. -/
theorem cell11_arrivals :
    iter 187 2853072658 = 1 ∧ iter 160 25677653921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2853072658 ↔ P 25677653921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2853072658 ≠ iter k 25677653921 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1209: u = 7331 + 1209*8192 = 9911459, B = 5709000466, arrivals 104/188. -/
theorem cell12_arrivals :
    iter 104 5709000466 = 1 ∧ iter 188 51381004193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5709000466 ↔ P 51381004193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 5709000466 = iter 187 51381004193 := by
  decide +kernel
/-- Cell 13 at j = 1209: u = 3235 + 1209*16384 = 19811491, B = 11411418898, arrivals 105/189. -/
theorem cell13_arrivals :
    iter 105 11411418898 = 1 ∧ iter 189 102702770081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11411418898 ↔ P 102702770081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 188, value 2. -/
theorem cell13_meet : iter 188 11411418898 = iter 188 102702770081 := by
  decide +kernel
/-- Cell 14 at j = 1209: u = 11427 + 1209*32768 = 39627939, B = 22825692946, arrivals 125/136. -/
theorem cell14_arrivals :
    iter 125 22825692946 = 1 ∧ iter 136 205431236513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22825692946 ↔ P 205431236513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 22825692946 ≠ iter k 205431236513 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1209: u = 27811 + 1209*131072 = 158493859, B = 91292462866, arrivals 192/192. -/
theorem cell16_arrivals :
    iter 192 91292462866 = 1 ∧ iter 192 821632165793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91292462866 ↔ P 821632165793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 152497910. -/
theorem cell16_meet : iter 33 91292462866 = iter 33 821632165793 := by
  decide +kernel
/-- Cell 17 at j = 1209: u = 224419 + 1209*262144 = 317156515, B = 182682152722, arrivals 139/139. -/
theorem cell17_arrivals :
    iter 139 182682152722 = 1 ∧ iter 139 1644139374497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182682152722 ↔ P 1644139374497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 74, value 161291. -/
theorem cell17_meet : iter 74 182682152722 = iter 74 1644139374497 := by
  decide +kernel
/-- Cell 18 at j = 1209: u = 93347 + 1209*524288 = 633957539, B = 365159542546, arrivals 110/148. -/
theorem cell18_arrivals :
    iter 110 365159542546 = 1 ∧ iter 148 3286435882913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365159542546 ↔ P 3286435882913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 147, value 2. -/
theorem cell18_meet : iter 147 365159542546 = iter 147 3286435882913 := by
  decide +kernel
/-- Cell 28 at j = 1209: u = 409824419 + 1209*452984832 = 548068486307, B = 315687448112914, arrivals 226/294. -/
theorem cell28_arrivals :
    iter 226 315687448112914 = 1 ∧ iter 294 2841187033016225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315687448112914 ↔ P 2841187033016225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 293, value 2. -/
theorem cell28_meet : iter 293 315687448112914 = iter 293 2841187033016225 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1209: [4, 5, 8, 9, 10, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 22295314 ≠ iter k 200657825 ∧
    iter k 44570386 ≠ iter k 401133473 ∧
    iter k 356790034 ≠ iter k 3211110305 ∧
    iter k 713486098 ≠ iter k 6421374881 ∧
    iter k 1426288402 ≠ iter k 12836595617 ∧
    iter k 2853072658 ≠ iter k 25677653921 ∧
    iter k 22825692946 ≠ iter k 205431236513 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1209

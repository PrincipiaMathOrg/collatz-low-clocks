set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4024.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4024, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4024 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4024.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4024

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










/-- Cell 0 at j = 4024: u = 0 + 4024*2 = 8048, B = 4635730, arrivals 165/138. -/
theorem cell0_arrivals :
    iter 165 4635730 = 1 ∧ iter 138 41721569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4635730 ↔ P 41721569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4635730 ≠ iter k 41721569 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4024: u = 1 + 4024*4 = 16097, B = 9271954, arrivals 128/128. -/
theorem cell1_arrivals :
    iter 128 9271954 = 1 ∧ iter 128 83447585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9271954 ↔ P 83447585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 20, value 522137. -/
theorem cell1_meet : iter 20 9271954 = iter 20 83447585 := by
  decide +kernel
/-- Cell 2 at j = 4024: u = 7 + 4024*8 = 32199, B = 18546706, arrivals 40/205. -/
theorem cell2_arrivals :
    iter 40 18546706 = 1 ∧ iter 205 166920353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18546706 ↔ P 166920353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18546706 ≠ iter k 166920353 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4024: u = 11 + 4024*16 = 64395, B = 37091602, arrivals 206/252. -/
theorem cell3_arrivals :
    iter 206 37091602 = 1 ∧ iter 252 333824417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37091602 ↔ P 333824417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 251, value 2. -/
theorem cell3_meet : iter 251 37091602 = iter 251 333824417 := by
  decide +kernel
/-- Cell 4 at j = 4024: u = 19 + 4024*32 = 128787, B = 74181394, arrivals 96/139. -/
theorem cell4_arrivals :
    iter 96 74181394 = 1 ∧ iter 139 667632545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74181394 ↔ P 667632545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 74181394 ≠ iter k 667632545 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4024: u = 3 + 4024*64 = 257539, B = 148342546, arrivals 143/97. -/
theorem cell5_arrivals :
    iter 143 148342546 = 1 ∧ iter 97 1335082913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148342546 ↔ P 1335082913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 142, value 2. -/
theorem cell5_meet : iter 142 148342546 = iter 142 1335082913 := by
  decide +kernel
/-- Cell 6 at j = 4024: u = 99 + 4024*128 = 515171, B = 296738578, arrivals 114/95. -/
theorem cell6_arrivals :
    iter 114 296738578 = 1 ∧ iter 95 2670647201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296738578 ↔ P 2670647201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 296738578 ≠ iter k 2670647201 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4024: u = 35 + 4024*256 = 1030179, B = 593383186, arrivals 210/210. -/
theorem cell7_arrivals :
    iter 210 593383186 = 1 ∧ iter 210 5340448673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593383186 ↔ P 5340448673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 59405321. -/
theorem cell7_meet : iter 16 593383186 = iter 16 5340448673 := by
  decide +kernel
/-- Cell 8 at j = 4024: u = 419 + 4024*512 = 2060707, B = 1186967314, arrivals 238/238. -/
theorem cell8_arrivals :
    iter 238 1186967314 = 1 ∧ iter 238 10682705825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1186967314 ↔ P 10682705825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 89123069. -/
theorem cell8_meet : iter 18 1186967314 = iter 18 10682705825 := by
  decide +kernel
/-- Cell 9 at j = 4024: u = 675 + 4024*1024 = 4121251, B = 2373840658, arrivals 101/144. -/
theorem cell9_arrivals :
    iter 101 2373840658 = 1 ∧ iter 144 21364565921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2373840658 ↔ P 21364565921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2373840658 ≠ iter k 21364565921 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4024: u = 163 + 4024*2048 = 8241315, B = 4746997522, arrivals 118/148. -/
theorem cell10_arrivals :
    iter 118 4746997522 = 1 ∧ iter 148 42722977697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4746997522 ↔ P 42722977697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 147, value 2. -/
theorem cell10_meet : iter 147 4746997522 = iter 147 42722977697 := by
  decide +kernel
/-- Cell 11 at j = 4024: u = 1187 + 4024*4096 = 16483491, B = 9494490898, arrivals 214/149. -/
theorem cell11_arrivals :
    iter 214 9494490898 = 1 ∧ iter 149 85450418081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9494490898 ↔ P 85450418081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9494490898 ≠ iter k 85450418081 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4024: u = 7331 + 4024*8192 = 32971939, B = 18991836946, arrivals 139/147. -/
theorem cell12_arrivals :
    iter 139 18991836946 = 1 ∧ iter 147 170926532513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18991836946 ↔ P 170926532513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 146, value 2. -/
theorem cell12_meet : iter 146 18991836946 = iter 146 170926532513 := by
  decide +kernel
/-- Cell 13 at j = 4024: u = 3235 + 4024*16384 = 65932451, B = 37977091858, arrivals 105/151. -/
theorem cell13_arrivals :
    iter 105 37977091858 = 1 ∧ iter 151 341793826721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37977091858 ↔ P 341793826721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 150, value 2. -/
theorem cell13_meet : iter 150 37977091858 = iter 150 341793826721 := by
  decide +kernel
/-- Cell 14 at j = 4024: u = 11427 + 4024*32768 = 131869859, B = 75957038866, arrivals 152/87. -/
theorem cell14_arrivals :
    iter 152 75957038866 = 1 ∧ iter 87 683613349793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75957038866 ↔ P 683613349793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 75957038866 ≠ iter k 683613349793 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4024: u = 27811 + 4024*131072 = 527461539, B = 303817846546, arrivals 151/89. -/
theorem cell16_arrivals :
    iter 151 303817846546 = 1 ∧ iter 89 2734360618913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303817846546 ↔ P 2734360618913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 150, value 2. -/
theorem cell16_meet : iter 150 303817846546 = iter 150 2734360618913 := by
  decide +kernel
/-- Cell 17 at j = 4024: u = 224419 + 4024*262144 = 1055091875, B = 607732920082, arrivals 144/155. -/
theorem cell17_arrivals :
    iter 144 607732920082 = 1 ∧ iter 155 5469596280737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607732920082 ↔ P 5469596280737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 607732920082 ≠ iter k 5469596280737 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4024: u = 93347 + 4024*524288 = 2109828259, B = 1215261077266, arrivals 91/183. -/
theorem cell18_arrivals :
    iter 91 1215261077266 = 1 ∧ iter 183 10937349695393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1215261077266 ↔ P 10937349695393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 1215261077266 = iter 182 10937349695393 := by
  decide +kernel
/-- Cell 28 at j = 4024: u = 409824419 + 4024*452984832 = 1823220788387, B = 1050175174110994, arrivals 234/196. -/
theorem cell28_arrivals :
    iter 234 1050175174110994 = 1 ∧ iter 196 9451576566998945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1050175174110994 ↔ P 9451576566998945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 233, value 2. -/
theorem cell28_meet : iter 233 1050175174110994 = iter 233 9451576566998945 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 4024: [0, 2, 4, 6, 9, 11, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4635730 ≠ iter k 41721569 ∧
    iter k 18546706 ≠ iter k 166920353 ∧
    iter k 74181394 ≠ iter k 667632545 ∧
    iter k 296738578 ≠ iter k 2670647201 ∧
    iter k 2373840658 ≠ iter k 21364565921 ∧
    iter k 9494490898 ≠ iter k 85450418081 ∧
    iter k 75957038866 ≠ iter k 683613349793 ∧
    iter k 607732920082 ≠ iter k 5469596280737 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4024

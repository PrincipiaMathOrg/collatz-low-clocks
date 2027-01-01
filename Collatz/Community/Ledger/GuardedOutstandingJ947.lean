set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 947.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 947, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 947 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 947.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ947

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










/-- Cell 0 at j = 947: u = 0 + 947*2 = 1894, B = 1091026, arrivals 144/128. -/
theorem cell0_arrivals :
    iter 144 1091026 = 1 ∧ iter 128 9819233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1091026 ↔ P 9819233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 143, value 2. -/
theorem cell0_meet : iter 143 1091026 = iter 143 9819233 := by
  decide +kernel
/-- Cell 1 at j = 947: u = 1 + 947*4 = 3789, B = 2182546, arrivals 53/91. -/
theorem cell1_arrivals :
    iter 53 2182546 = 1 ∧ iter 91 19642913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2182546 ↔ P 19642913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 90, value 2. -/
theorem cell1_meet : iter 90 2182546 = iter 90 19642913 := by
  decide +kernel
/-- Cell 2 at j = 947: u = 7 + 947*8 = 7583, B = 4367890, arrivals 92/92. -/
theorem cell2_arrivals :
    iter 92 4367890 = 1 ∧ iter 92 39311009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4367890 ↔ P 39311009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 44, value 23375. -/
theorem cell2_meet : iter 44 4367890 = iter 44 39311009 := by
  decide +kernel
/-- Cell 3 at j = 947: u = 11 + 947*16 = 15163, B = 8733970, arrivals 82/139. -/
theorem cell3_arrivals :
    iter 82 8733970 = 1 ∧ iter 139 78605729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8733970 ↔ P 78605729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8733970 ≠ iter k 78605729 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 947: u = 19 + 947*32 = 30323, B = 17466130, arrivals 140/205. -/
theorem cell4_arrivals :
    iter 140 17466130 = 1 ∧ iter 205 157195169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17466130 ↔ P 157195169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 17466130 ≠ iter k 157195169 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 947: u = 3 + 947*64 = 60611, B = 34912018, arrivals 114/149. -/
theorem cell5_arrivals :
    iter 114 34912018 = 1 ∧ iter 149 314208161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34912018 ↔ P 314208161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 34912018 ≠ iter k 314208161 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 947: u = 99 + 947*128 = 121315, B = 69877522, arrivals 134/96. -/
theorem cell6_arrivals :
    iter 134 69877522 = 1 ∧ iter 96 628897697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69877522 ↔ P 628897697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 133, value 2. -/
theorem cell6_meet : iter 133 69877522 = iter 133 628897697 := by
  decide +kernel
/-- Cell 7 at j = 947: u = 35 + 947*256 = 242467, B = 139661074, arrivals 181/181. -/
theorem cell7_arrivals :
    iter 181 139661074 = 1 ∧ iter 181 1256949665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139661074 ↔ P 1256949665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 47188838. -/
theorem cell7_meet : iter 19 139661074 = iter 19 1256949665 := by
  decide +kernel
/-- Cell 8 at j = 947: u = 419 + 947*512 = 485283, B = 279523090, arrivals 68/120. -/
theorem cell8_arrivals :
    iter 68 279523090 = 1 ∧ iter 120 2515707809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279523090 ↔ P 2515707809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 119, value 2. -/
theorem cell8_meet : iter 119 279523090 = iter 119 2515707809 := by
  decide +kernel
/-- Cell 9 at j = 947: u = 675 + 947*1024 = 970403, B = 558952210, arrivals 61/88. -/
theorem cell9_arrivals :
    iter 61 558952210 = 1 ∧ iter 88 5030569889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558952210 ↔ P 5030569889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 558952210 ≠ iter k 5030569889 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 947: u = 163 + 947*2048 = 1939619, B = 1117220626, arrivals 119/138. -/
theorem cell10_arrivals :
    iter 119 1117220626 = 1 ∧ iter 138 10054985633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1117220626 ↔ P 10054985633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1117220626 ≠ iter k 10054985633 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 947: u = 1187 + 947*4096 = 3880099, B = 2234937106, arrivals 101/231. -/
theorem cell11_arrivals :
    iter 101 2234937106 = 1 ∧ iter 231 20114433953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2234937106 ↔ P 20114433953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 230, value 2. -/
theorem cell11_meet : iter 230 2234937106 = iter 230 20114433953 := by
  decide +kernel
/-- Cell 12 at j = 947: u = 7331 + 947*8192 = 7765155, B = 4472729362, arrivals 102/102. -/
theorem cell12_arrivals :
    iter 102 4472729362 = 1 ∧ iter 102 40254564257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4472729362 ↔ P 40254564257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 75, value 5924. -/
theorem cell12_meet : iter 75 4472729362 = iter 75 40254564257 := by
  decide +kernel
/-- Cell 13 at j = 947: u = 3235 + 947*16384 = 15518883, B = 8938876690, arrivals 187/252. -/
theorem cell13_arrivals :
    iter 187 8938876690 = 1 ∧ iter 252 80449890209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8938876690 ↔ P 80449890209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8938876690 ≠ iter k 80449890209 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 947: u = 11427 + 947*32768 = 31042723, B = 17880608530, arrivals 126/234. -/
theorem cell14_arrivals :
    iter 126 17880608530 = 1 ∧ iter 234 160925476769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17880608530 ↔ P 160925476769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 233, value 2. -/
theorem cell14_meet : iter 233 17880608530 = iter 233 160925476769 := by
  decide +kernel
/-- Cell 16 at j = 947: u = 27811 + 947*131072 = 124152995, B = 71512125202, arrivals 236/236. -/
theorem cell16_arrivals :
    iter 236 71512125202 = 1 ∧ iter 236 643609126817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71512125202 ↔ P 643609126817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 46, value 31890953. -/
theorem cell16_meet : iter 46 71512125202 = iter 46 643609126817 := by
  decide +kernel
/-- Cell 17 at j = 947: u = 224419 + 947*262144 = 248474787, B = 143121477394, arrivals 199/237. -/
theorem cell17_arrivals :
    iter 199 143121477394 = 1 ∧ iter 237 1288093296545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143121477394 ↔ P 1288093296545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 236, value 2. -/
theorem cell17_meet : iter 236 143121477394 = iter 236 1288093296545 := by
  decide +kernel
/-- Cell 18 at j = 947: u = 93347 + 947*524288 = 496594083, B = 286038191890, arrivals 192/257. -/
theorem cell18_arrivals :
    iter 192 286038191890 = 1 ∧ iter 257 2574343727009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286038191890 ↔ P 2574343727009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 286038191890 ≠ iter k 2574343727009 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 947: u = 409824419 + 947*452984832 = 429386460323, B = 247326601146130, arrivals 308/327. -/
theorem cell28_arrivals :
    iter 308 247326601146130 = 1 ∧ iter 327 2225939410315169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247326601146130 ↔ P 2225939410315169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 247326601146130 ≠ iter k 2225939410315169 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 947: [3, 4, 5, 9, 10, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8733970 ≠ iter k 78605729 ∧
    iter k 17466130 ≠ iter k 157195169 ∧
    iter k 34912018 ≠ iter k 314208161 ∧
    iter k 558952210 ≠ iter k 5030569889 ∧
    iter k 1117220626 ≠ iter k 10054985633 ∧
    iter k 8938876690 ≠ iter k 80449890209 ∧
    iter k 286038191890 ≠ iter k 2574343727009 ∧
    iter k 247326601146130 ≠ iter k 2225939410315169 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ947

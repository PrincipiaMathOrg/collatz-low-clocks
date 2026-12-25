set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2002.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2002, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2002 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2002.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2002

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










/-- Cell 0 at j = 2002: u = 0 + 2002*2 = 4004, B = 2306386, arrivals 210/126. -/
theorem cell0_arrivals :
    iter 210 2306386 = 1 ∧ iter 126 20757473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2306386 ↔ P 20757473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 209, value 2. -/
theorem cell0_meet : iter 209 2306386 = iter 209 20757473 := by
  decide +kernel
/-- Cell 1 at j = 2002: u = 1 + 2002*4 = 8009, B = 4613266, arrivals 119/119. -/
theorem cell1_arrivals :
    iter 119 4613266 = 1 ∧ iter 119 41519393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4613266 ↔ P 41519393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 64, value 155. -/
theorem cell1_meet : iter 64 4613266 = iter 64 41519393 := by
  decide +kernel
/-- Cell 2 at j = 2002: u = 7 + 2002*8 = 16023, B = 9229330, arrivals 55/139. -/
theorem cell2_arrivals :
    iter 55 9229330 = 1 ∧ iter 139 83063969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9229330 ↔ P 83063969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 138, value 2. -/
theorem cell2_meet : iter 138 9229330 = iter 138 83063969 := by
  decide +kernel
/-- Cell 3 at j = 2002: u = 11 + 2002*16 = 32043, B = 18456850, arrivals 124/148. -/
theorem cell3_arrivals :
    iter 124 18456850 = 1 ∧ iter 148 166111649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18456850 ↔ P 166111649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 147, value 2. -/
theorem cell3_meet : iter 147 18456850 = iter 147 166111649 := by
  decide +kernel
/-- Cell 4 at j = 2002: u = 19 + 2002*32 = 64083, B = 36911890, arrivals 57/130. -/
theorem cell4_arrivals :
    iter 57 36911890 = 1 ∧ iter 130 332207009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36911890 ↔ P 332207009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 36911890 ≠ iter k 332207009 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2002: u = 3 + 2002*64 = 128131, B = 73803538, arrivals 142/142. -/
theorem cell5_arrivals :
    iter 142 73803538 = 1 ∧ iter 142 664231841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73803538 ↔ P 664231841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 75, value 23753. -/
theorem cell5_meet : iter 75 73803538 = iter 75 664231841 := by
  decide +kernel
/-- Cell 6 at j = 2002: u = 99 + 2002*128 = 256355, B = 147660562, arrivals 143/143. -/
theorem cell6_arrivals :
    iter 143 147660562 = 1 ∧ iter 143 1328945057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147660562 ↔ P 1328945057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 114, value 911. -/
theorem cell6_meet : iter 114 147660562 = iter 114 1328945057 := by
  decide +kernel
/-- Cell 7 at j = 2002: u = 35 + 2002*256 = 512547, B = 295227154, arrivals 163/171. -/
theorem cell7_arrivals :
    iter 163 295227154 = 1 ∧ iter 171 2657044385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295227154 ↔ P 2657044385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 170, value 2. -/
theorem cell7_meet : iter 170 295227154 = iter 170 2657044385 := by
  decide +kernel
/-- Cell 8 at j = 2002: u = 419 + 2002*512 = 1025443, B = 590655250, arrivals 145/145. -/
theorem cell8_arrivals :
    iter 145 590655250 = 1 ∧ iter 145 5315897249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590655250 ↔ P 5315897249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 99785621. -/
theorem cell8_meet : iter 20 590655250 = iter 20 5315897249 := by
  decide +kernel
/-- Cell 9 at j = 2002: u = 675 + 2002*1024 = 2050723, B = 1181216530, arrivals 89/89. -/
theorem cell9_arrivals :
    iter 89 1181216530 = 1 ∧ iter 89 10630948769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1181216530 ↔ P 10630948769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 56124947. -/
theorem cell9_meet : iter 25 1181216530 = iter 25 10630948769 := by
  decide +kernel
/-- Cell 10 at j = 2002: u = 163 + 2002*2048 = 4100259, B = 2361749266, arrivals 220/220. -/
theorem cell10_arrivals :
    iter 220 2361749266 = 1 ∧ iter 220 21255743393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2361749266 ↔ P 21255743393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 154, value 47. -/
theorem cell10_meet : iter 154 2361749266 = iter 154 21255743393 := by
  decide +kernel
/-- Cell 11 at j = 2002: u = 1187 + 2002*4096 = 8201379, B = 4723994386, arrivals 132/132. -/
theorem cell11_arrivals :
    iter 132 4723994386 = 1 ∧ iter 132 42515949473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4723994386 ↔ P 42515949473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 53, value 11998163. -/
theorem cell11_meet : iter 53 4723994386 = iter 53 42515949473 := by
  decide +kernel
/-- Cell 12 at j = 2002: u = 7331 + 2002*8192 = 16407715, B = 9450843922, arrivals 203/203. -/
theorem cell12_arrivals :
    iter 203 9450843922 = 1 ∧ iter 203 85057595297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9450843922 ↔ P 85057595297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 65, value 38449100. -/
theorem cell12_meet : iter 65 9450843922 = iter 65 85057595297 := by
  decide +kernel
/-- Cell 13 at j = 2002: u = 3235 + 2002*16384 = 32804003, B = 18895105810, arrivals 131/131. -/
theorem cell13_arrivals :
    iter 131 18895105810 = 1 ∧ iter 131 170055952289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18895105810 ↔ P 170055952289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 42, value 14980097. -/
theorem cell13_meet : iter 42 18895105810 = iter 42 170055952289 := by
  decide +kernel
/-- Cell 14 at j = 2002: u = 11427 + 2002*32768 = 65612963, B = 37793066770, arrivals 224/205. -/
theorem cell14_arrivals :
    iter 224 37793066770 = 1 ∧ iter 205 340137600929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37793066770 ↔ P 340137600929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 37793066770 ≠ iter k 340137600929 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2002: u = 27811 + 2002*131072 = 262433955, B = 151161958162, arrivals 137/153. -/
theorem cell16_arrivals :
    iter 137 151161958162 = 1 ∧ iter 153 1360457623457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151161958162 ↔ P 1360457623457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 152, value 2. -/
theorem cell16_meet : iter 152 151161958162 = iter 152 1360457623457 := by
  decide +kernel
/-- Cell 17 at j = 2002: u = 224419 + 2002*262144 = 525036707, B = 302421143314, arrivals 143/238. -/
theorem cell17_arrivals :
    iter 143 302421143314 = 1 ∧ iter 238 2721790289825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302421143314 ↔ P 2721790289825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 302421143314 ≠ iter k 2721790289825 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2002: u = 93347 + 2002*524288 = 1049717923, B = 604637523730, arrivals 228/163. -/
theorem cell18_arrivals :
    iter 228 604637523730 = 1 ∧ iter 163 5441737713569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604637523730 ↔ P 5441737713569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 604637523730 ≠ iter k 5441737713569 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2002: u = 409824419 + 2002*452984832 = 907285458083, B = 522596423855890, arrivals 149/149. -/
theorem cell28_arrivals :
    iter 149 522596423855890 = 1 ∧ iter 149 4703367814703009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522596423855890 ↔ P 4703367814703009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 91, value 2566181. -/
theorem cell28_meet : iter 91 522596423855890 = iter 91 4703367814703009 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2002: [4, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 36911890 ≠ iter k 332207009 ∧
    iter k 37793066770 ≠ iter k 340137600929 ∧
    iter k 302421143314 ≠ iter k 2721790289825 ∧
    iter k 604637523730 ≠ iter k 5441737713569 :=
  ⟨cell4_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2002

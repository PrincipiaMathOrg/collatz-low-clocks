set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1455.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1455, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1455 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1455.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1455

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










/-- Cell 0 at j = 1455: u = 0 + 1455*2 = 2910, B = 1676242, arrivals 78/78. -/
theorem cell0_arrivals :
    iter 78 1676242 = 1 ∧ iter 78 15086177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1676242 ↔ P 15086177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 63, value 38. -/
theorem cell0_meet : iter 63 1676242 = iter 63 15086177 := by
  decide +kernel
/-- Cell 1 at j = 1455: u = 1 + 1455*4 = 5821, B = 3352978, arrivals 90/117. -/
theorem cell1_arrivals :
    iter 90 3352978 = 1 ∧ iter 117 30176801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3352978 ↔ P 30176801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3352978 ≠ iter k 30176801 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1455: u = 7 + 1455*8 = 11647, B = 6708754, arrivals 137/83. -/
theorem cell2_arrivals :
    iter 137 6708754 = 1 ∧ iter 83 60378785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6708754 ↔ P 60378785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 136, value 2. -/
theorem cell2_meet : iter 136 6708754 = iter 136 60378785 := by
  decide +kernel
/-- Cell 3 at j = 1455: u = 11 + 1455*16 = 23291, B = 13415698, arrivals 81/81. -/
theorem cell3_arrivals :
    iter 81 13415698 = 1 ∧ iter 81 120741281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13415698 ↔ P 120741281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 478082. -/
theorem cell3_meet : iter 27 13415698 = iter 27 120741281 := by
  decide +kernel
/-- Cell 4 at j = 1455: u = 19 + 1455*32 = 46579, B = 26829586, arrivals 147/82. -/
theorem cell4_arrivals :
    iter 147 26829586 = 1 ∧ iter 82 241466273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26829586 ↔ P 241466273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 26829586 ≠ iter k 241466273 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1455: u = 3 + 1455*64 = 93123, B = 53638930, arrivals 159/159. -/
theorem cell5_arrivals :
    iter 159 53638930 = 1 ∧ iter 159 482750369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53638930 ↔ P 482750369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 7257620. -/
theorem cell5_meet : iter 33 53638930 = iter 33 482750369 := by
  decide +kernel
/-- Cell 6 at j = 1455: u = 99 + 1455*128 = 186339, B = 107331346, arrivals 122/141. -/
theorem cell6_arrivals :
    iter 122 107331346 = 1 ∧ iter 141 965982113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107331346 ↔ P 965982113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 107331346 ≠ iter k 965982113 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1455: u = 35 + 1455*256 = 372515, B = 214568722, arrivals 85/85. -/
theorem cell7_arrivals :
    iter 85 214568722 = 1 ∧ iter 85 1931118497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214568722 ↔ P 1931118497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 48332477. -/
theorem cell7_meet : iter 18 214568722 = iter 18 1931118497 := by
  decide +kernel
/-- Cell 8 at j = 1455: u = 419 + 1455*512 = 745379, B = 429338386, arrivals 124/162. -/
theorem cell8_arrivals :
    iter 124 429338386 = 1 ∧ iter 162 3864045473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429338386 ↔ P 3864045473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 161, value 2. -/
theorem cell8_meet : iter 161 429338386 = iter 161 3864045473 := by
  decide +kernel
/-- Cell 9 at j = 1455: u = 675 + 1455*1024 = 1490595, B = 858582802, arrivals 117/152. -/
theorem cell9_arrivals :
    iter 117 858582802 = 1 ∧ iter 152 7727245217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 858582802 ↔ P 7727245217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 858582802 ≠ iter k 7727245217 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1455: u = 163 + 1455*2048 = 2980003, B = 1716481810, arrivals 91/153. -/
theorem cell10_arrivals :
    iter 91 1716481810 = 1 ∧ iter 153 15448336289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1716481810 ↔ P 15448336289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 152, value 2. -/
theorem cell10_meet : iter 152 1716481810 = iter 152 15448336289 := by
  decide +kernel
/-- Cell 11 at j = 1455: u = 1187 + 1455*4096 = 5960867, B = 3433459474, arrivals 146/119. -/
theorem cell11_arrivals :
    iter 146 3433459474 = 1 ∧ iter 119 30901135265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3433459474 ↔ P 30901135265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3433459474 ≠ iter k 30901135265 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1455: u = 7331 + 1455*8192 = 11926691, B = 6869774098, arrivals 93/166. -/
theorem cell12_arrivals :
    iter 93 6869774098 = 1 ∧ iter 166 61827966881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6869774098 ↔ P 61827966881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6869774098 ≠ iter k 61827966881 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1455: u = 3235 + 1455*16384 = 23841955, B = 13732966162, arrivals 148/194. -/
theorem cell13_arrivals :
    iter 148 13732966162 = 1 ∧ iter 194 123596695457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13732966162 ↔ P 123596695457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 193, value 2. -/
theorem cell13_meet : iter 193 13732966162 = iter 193 123596695457 := by
  decide +kernel
/-- Cell 14 at j = 1455: u = 11427 + 1455*32768 = 47688867, B = 27468787474, arrivals 130/130. -/
theorem cell14_arrivals :
    iter 130 27468787474 = 1 ∧ iter 130 247219087265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27468787474 ↔ P 247219087265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 70, value 388028. -/
theorem cell14_meet : iter 70 27468787474 = iter 70 247219087265 := by
  decide +kernel
/-- Cell 16 at j = 1455: u = 27811 + 1455*131072 = 190737571, B = 109864840978, arrivals 124/124. -/
theorem cell16_arrivals :
    iter 124 109864840978 = 1 ∧ iter 124 988783568801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109864840978 ↔ P 988783568801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 43550588. -/
theorem cell16_meet : iter 43 109864840978 = iter 43 988783568801 := by
  decide +kernel
/-- Cell 17 at j = 1455: u = 224419 + 1455*262144 = 381643939, B = 219826908946, arrivals 171/133. -/
theorem cell17_arrivals :
    iter 171 219826908946 = 1 ∧ iter 133 1978442180513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219826908946 ↔ P 1978442180513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 170, value 2. -/
theorem cell17_meet : iter 170 219826908946 = iter 170 1978442180513 := by
  decide +kernel
/-- Cell 18 at j = 1455: u = 93347 + 1455*524288 = 762932387, B = 439449054994, arrivals 153/161. -/
theorem cell18_arrivals :
    iter 153 439449054994 = 1 ∧ iter 161 3955041494945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439449054994 ↔ P 3955041494945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 160, value 2. -/
theorem cell18_meet : iter 160 439449054994 = iter 160 3955041494945 := by
  decide +kernel
/-- Cell 28 at j = 1455: u = 409824419 + 1455*452984832 = 659502754979, B = 379873586867986, arrivals 185/334. -/
theorem cell28_arrivals :
    iter 185 379873586867986 = 1 ∧ iter 334 3418862281811873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379873586867986 ↔ P 3418862281811873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 379873586867986 ≠ iter k 3418862281811873 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1455: [1, 4, 6, 9, 11, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3352978 ≠ iter k 30176801 ∧
    iter k 26829586 ≠ iter k 241466273 ∧
    iter k 107331346 ≠ iter k 965982113 ∧
    iter k 858582802 ≠ iter k 7727245217 ∧
    iter k 3433459474 ≠ iter k 30901135265 ∧
    iter k 6869774098 ≠ iter k 61827966881 ∧
    iter k 379873586867986 ≠ iter k 3418862281811873 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1455

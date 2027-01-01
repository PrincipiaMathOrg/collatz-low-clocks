set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3702.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3702, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3702 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3702.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3702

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










/-- Cell 0 at j = 3702: u = 0 + 3702*2 = 7404, B = 4264786, arrivals 100/119. -/
theorem cell0_arrivals :
    iter 100 4264786 = 1 ∧ iter 119 38383073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4264786 ↔ P 38383073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4264786 ≠ iter k 38383073 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3702: u = 1 + 3702*4 = 14809, B = 8530066, arrivals 101/101. -/
theorem cell1_arrivals :
    iter 101 8530066 = 1 ∧ iter 101 76770593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8530066 ↔ P 76770593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 18, value 640478. -/
theorem cell1_meet : iter 18 8530066 = iter 18 76770593 := by
  decide +kernel
/-- Cell 2 at j = 3702: u = 7 + 3702*8 = 29623, B = 17062930, arrivals 154/105. -/
theorem cell2_arrivals :
    iter 154 17062930 = 1 ∧ iter 105 153566369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17062930 ↔ P 153566369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17062930 ≠ iter k 153566369 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3702: u = 11 + 3702*16 = 59243, B = 34124050, arrivals 152/144. -/
theorem cell3_arrivals :
    iter 152 34124050 = 1 ∧ iter 144 307116449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34124050 ↔ P 307116449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 151, value 2. -/
theorem cell3_meet : iter 151 34124050 = iter 151 307116449 := by
  decide +kernel
/-- Cell 4 at j = 3702: u = 19 + 3702*32 = 118483, B = 68246290, arrivals 72/180. -/
theorem cell4_arrivals :
    iter 72 68246290 = 1 ∧ iter 180 614216609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68246290 ↔ P 614216609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 179, value 2. -/
theorem cell4_meet : iter 179 68246290 = iter 179 614216609 := by
  decide +kernel
/-- Cell 5 at j = 3702: u = 3 + 3702*64 = 236931, B = 136472338, arrivals 173/116. -/
theorem cell5_arrivals :
    iter 173 136472338 = 1 ∧ iter 116 1228251041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136472338 ↔ P 1228251041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 136472338 ≠ iter k 1228251041 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3702: u = 99 + 3702*128 = 473955, B = 272998162, arrivals 106/144. -/
theorem cell6_arrivals :
    iter 106 272998162 = 1 ∧ iter 144 2456983457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272998162 ↔ P 2456983457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 143, value 2. -/
theorem cell6_meet : iter 143 272998162 = iter 143 2456983457 := by
  decide +kernel
/-- Cell 7 at j = 3702: u = 35 + 3702*256 = 947747, B = 545902354, arrivals 175/80. -/
theorem cell7_arrivals :
    iter 175 545902354 = 1 ∧ iter 80 4913121185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545902354 ↔ P 4913121185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 545902354 ≠ iter k 4913121185 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3702: u = 419 + 3702*512 = 1895843, B = 1092005650, arrivals 92/76. -/
theorem cell8_arrivals :
    iter 92 1092005650 = 1 ∧ iter 76 9828050849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1092005650 ↔ P 9828050849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 91, value 2. -/
theorem cell8_meet : iter 91 1092005650 = iter 91 9828050849 := by
  decide +kernel
/-- Cell 9 at j = 3702: u = 675 + 3702*1024 = 3791523, B = 2183917330, arrivals 150/250. -/
theorem cell9_arrivals :
    iter 150 2183917330 = 1 ∧ iter 250 19655255969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2183917330 ↔ P 19655255969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 249, value 2. -/
theorem cell9_meet : iter 249 2183917330 = iter 249 19655255969 := by
  decide +kernel
/-- Cell 10 at j = 3702: u = 163 + 3702*2048 = 7581859, B = 4367150866, arrivals 178/178. -/
theorem cell10_arrivals :
    iter 178 4367150866 = 1 ∧ iter 178 39304357793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4367150866 ↔ P 39304357793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 121, value 1883. -/
theorem cell10_meet : iter 121 4367150866 = iter 121 39304357793 := by
  decide +kernel
/-- Cell 11 at j = 3702: u = 1187 + 3702*4096 = 15164579, B = 8734797586, arrivals 160/179. -/
theorem cell11_arrivals :
    iter 160 8734797586 = 1 ∧ iter 179 78613178273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8734797586 ↔ P 78613178273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8734797586 ≠ iter k 78613178273 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3702: u = 7331 + 3702*8192 = 30334115, B = 17472450322, arrivals 161/180. -/
theorem cell12_arrivals :
    iter 161 17472450322 = 1 ∧ iter 180 157252052897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17472450322 ↔ P 157252052897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17472450322 ≠ iter k 157252052897 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3702: u = 3235 + 3702*16384 = 60656803, B = 34938318610, arrivals 154/162. -/
theorem cell13_arrivals :
    iter 154 34938318610 = 1 ∧ iter 162 314444867489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34938318610 ↔ P 314444867489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 161, value 2. -/
theorem cell13_meet : iter 161 34938318610 = iter 161 314444867489 := by
  decide +kernel
/-- Cell 14 at j = 3702: u = 11427 + 3702*32768 = 121318563, B = 69879492370, arrivals 117/198. -/
theorem cell14_arrivals :
    iter 117 69879492370 = 1 ∧ iter 198 628915431329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69879492370 ↔ P 628915431329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 69879492370 ≠ iter k 628915431329 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3702: u = 27811 + 3702*131072 = 485256355, B = 279507660562, arrivals 165/165. -/
theorem cell16_arrivals :
    iter 165 279507660562 = 1 ∧ iter 165 2515568945057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279507660562 ↔ P 2515568945057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 175087019. -/
theorem cell16_meet : iter 36 279507660562 = iter 36 2515568945057 := by
  decide +kernel
/-- Cell 17 at j = 3702: u = 224419 + 3702*262144 = 970681507, B = 559112548114, arrivals 101/101. -/
theorem cell17_arrivals :
    iter 101 559112548114 = 1 ∧ iter 101 5032012933025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559112548114 ↔ P 5032012933025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 72, value 219392. -/
theorem cell17_meet : iter 72 559112548114 = iter 72 5032012933025 := by
  decide +kernel
/-- Cell 18 at j = 3702: u = 93347 + 3702*524288 = 1941007523, B = 1118020333330, arrivals 324/186. -/
theorem cell18_arrivals :
    iter 324 1118020333330 = 1 ∧ iter 186 10062182999969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1118020333330 ↔ P 10062182999969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 323, value 2. -/
theorem cell18_meet : iter 323 1118020333330 = iter 323 10062182999969 := by
  decide +kernel
/-- Cell 28 at j = 3702: u = 409824419 + 3702*452984832 = 1677359672483, B = 966159171350290, arrivals 191/207. -/
theorem cell28_arrivals :
    iter 191 966159171350290 = 1 ∧ iter 207 8695432542152609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 966159171350290 ↔ P 8695432542152609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 206, value 2. -/
theorem cell28_meet : iter 206 966159171350290 = iter 206 8695432542152609 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3702: [0, 2, 5, 7, 11, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4264786 ≠ iter k 38383073 ∧
    iter k 17062930 ≠ iter k 153566369 ∧
    iter k 136472338 ≠ iter k 1228251041 ∧
    iter k 545902354 ≠ iter k 4913121185 ∧
    iter k 8734797586 ≠ iter k 78613178273 ∧
    iter k 17472450322 ≠ iter k 157252052897 ∧
    iter k 69879492370 ≠ iter k 628915431329 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3702

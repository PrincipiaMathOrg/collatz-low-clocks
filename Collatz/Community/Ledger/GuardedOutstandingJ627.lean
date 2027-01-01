set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 627.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 627, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 627 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 627.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ627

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










/-- Cell 0 at j = 627: u = 0 + 627*2 = 1254, B = 722386, arrivals 137/80. -/
theorem cell0_arrivals :
    iter 137 722386 = 1 ∧ iter 80 6501473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 722386 ↔ P 6501473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 722386 ≠ iter k 6501473 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 627: u = 1 + 627*4 = 2509, B = 1445266, arrivals 138/100. -/
theorem cell1_arrivals :
    iter 138 1445266 = 1 ∧ iter 100 13007393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1445266 ↔ P 13007393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 137, value 2. -/
theorem cell1_meet : iter 137 1445266 = iter 137 13007393 := by
  decide +kernel
/-- Cell 2 at j = 627: u = 7 + 627*8 = 5023, B = 2893330, arrivals 82/139. -/
theorem cell2_arrivals :
    iter 82 2893330 = 1 ∧ iter 139 26039969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2893330 ↔ P 26039969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2893330 ≠ iter k 26039969 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 627: u = 11 + 627*16 = 10043, B = 5784850, arrivals 151/113. -/
theorem cell3_arrivals :
    iter 151 5784850 = 1 ∧ iter 113 52063649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5784850 ↔ P 52063649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 150, value 2. -/
theorem cell3_meet : iter 150 5784850 = iter 150 52063649 := by
  decide +kernel
/-- Cell 4 at j = 627: u = 19 + 627*32 = 20083, B = 11567890, arrivals 160/160. -/
theorem cell4_arrivals :
    iter 160 11567890 = 1 ∧ iter 160 104111009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11567890 ↔ P 104111009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 45, value 30953. -/
theorem cell4_meet : iter 45 11567890 = iter 45 104111009 := by
  decide +kernel
/-- Cell 5 at j = 627: u = 3 + 627*64 = 40131, B = 23115538, arrivals 107/169. -/
theorem cell5_arrivals :
    iter 107 23115538 = 1 ∧ iter 169 208039841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23115538 ↔ P 208039841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 168, value 2. -/
theorem cell5_meet : iter 168 23115538 = iter 168 208039841 := by
  decide +kernel
/-- Cell 6 at j = 627: u = 99 + 627*128 = 80355, B = 46284562, arrivals 86/162. -/
theorem cell6_arrivals :
    iter 86 46284562 = 1 ∧ iter 162 416561057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46284562 ↔ P 416561057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 161, value 2. -/
theorem cell6_meet : iter 161 46284562 = iter 161 416561057 := by
  decide +kernel
/-- Cell 7 at j = 627: u = 35 + 627*256 = 160547, B = 92475154, arrivals 163/163. -/
theorem cell7_arrivals :
    iter 163 92475154 = 1 ∧ iter 163 832276385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92475154 ↔ P 832276385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 31245608. -/
theorem cell7_meet : iter 19 92475154 = iter 19 832276385 := by
  decide +kernel
/-- Cell 8 at j = 627: u = 419 + 627*512 = 321443, B = 185151250, arrivals 126/183. -/
theorem cell8_arrivals :
    iter 126 185151250 = 1 ∧ iter 183 1666361249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185151250 ↔ P 1666361249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 185151250 ≠ iter k 1666361249 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 627: u = 675 + 627*1024 = 642723, B = 370208530, arrivals 62/184. -/
theorem cell9_arrivals :
    iter 62 370208530 = 1 ∧ iter 184 3331876769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370208530 ↔ P 3331876769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 183, value 2. -/
theorem cell9_meet : iter 183 370208530 = iter 183 3331876769 := by
  decide +kernel
/-- Cell 10 at j = 627: u = 163 + 627*2048 = 1284259, B = 739733266, arrivals 212/212. -/
theorem cell10_arrivals :
    iter 212 739733266 = 1 ∧ iter 212 6657599393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 739733266 ↔ P 6657599393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 157, value 318071. -/
theorem cell10_meet : iter 157 739733266 = iter 157 6657599393 := by
  decide +kernel
/-- Cell 11 at j = 627: u = 1187 + 627*4096 = 2569379, B = 1479962386, arrivals 110/129. -/
theorem cell11_arrivals :
    iter 110 1479962386 = 1 ∧ iter 129 13319661473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1479962386 ↔ P 13319661473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1479962386 ≠ iter k 13319661473 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 627: u = 7331 + 627*8192 = 5143715, B = 2962779922, arrivals 149/233. -/
theorem cell12_arrivals :
    iter 149 2962779922 = 1 ∧ iter 233 26665019297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2962779922 ↔ P 26665019297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 232, value 2. -/
theorem cell12_meet : iter 232 2962779922 = iter 232 26665019297 := by
  decide +kernel
/-- Cell 13 at j = 627: u = 3235 + 627*16384 = 10276003, B = 5918977810, arrivals 188/253. -/
theorem cell13_arrivals :
    iter 188 5918977810 = 1 ∧ iter 253 53270800289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5918977810 ↔ P 53270800289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5918977810 ≠ iter k 53270800289 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 627: u = 11427 + 627*32768 = 20556963, B = 11840810770, arrivals 113/227. -/
theorem cell14_arrivals :
    iter 113 11840810770 = 1 ∧ iter 227 106567296929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11840810770 ↔ P 106567296929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 226, value 2. -/
theorem cell14_meet : iter 226 11840810770 = iter 226 106567296929 := by
  decide +kernel
/-- Cell 16 at j = 627: u = 27811 + 627*131072 = 82209955, B = 47352934162, arrivals 118/118. -/
theorem cell16_arrivals :
    iter 118 47352934162 = 1 ∧ iter 118 426176407457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47352934162 ↔ P 426176407457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 316399547. -/
theorem cell16_meet : iter 31 47352934162 = iter 31 426176407457 := by
  decide +kernel
/-- Cell 17 at j = 627: u = 224419 + 627*262144 = 164588707, B = 94803095314, arrivals 162/162. -/
theorem cell17_arrivals :
    iter 162 94803095314 = 1 ∧ iter 162 853227857825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94803095314 ↔ P 853227857825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 93, value 3143. -/
theorem cell17_meet : iter 93 94803095314 = iter 93 853227857825 := by
  decide +kernel
/-- Cell 18 at j = 627: u = 93347 + 627*524288 = 328821923, B = 189401427730, arrivals 193/166. -/
theorem cell18_arrivals :
    iter 193 189401427730 = 1 ∧ iter 166 1704612849569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189401427730 ↔ P 1704612849569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 189401427730 ≠ iter k 1704612849569 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 627: u = 409824419 + 627*452984832 = 284431314083, B = 163832436911890, arrivals 244/187. -/
theorem cell28_arrivals :
    iter 244 163832436911890 = 1 ∧ iter 187 1474491932207009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163832436911890 ↔ P 1474491932207009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 163832436911890 ≠ iter k 1474491932207009 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 627: [0, 2, 8, 11, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 722386 ≠ iter k 6501473 ∧
    iter k 2893330 ≠ iter k 26039969 ∧
    iter k 185151250 ≠ iter k 1666361249 ∧
    iter k 1479962386 ≠ iter k 13319661473 ∧
    iter k 5918977810 ≠ iter k 53270800289 ∧
    iter k 189401427730 ≠ iter k 1704612849569 ∧
    iter k 163832436911890 ≠ iter k 1474491932207009 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ627

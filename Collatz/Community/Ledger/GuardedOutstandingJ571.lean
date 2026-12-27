set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 571.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 571, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 571 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 571.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ571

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










/-- Cell 0 at j = 571: u = 0 + 571*2 = 1142, B = 657874, arrivals 102/159. -/
theorem cell0_arrivals :
    iter 102 657874 = 1 ∧ iter 159 5920865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 657874 ↔ P 5920865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 657874 ≠ iter k 5920865 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 571: u = 1 + 571*4 = 2285, B = 1316242, arrivals 49/87. -/
theorem cell1_arrivals :
    iter 49 1316242 = 1 ∧ iter 87 11846177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1316242 ↔ P 11846177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 86, value 2. -/
theorem cell1_meet : iter 86 1316242 = iter 86 11846177 := by
  decide +kernel
/-- Cell 2 at j = 571: u = 7 + 571*8 = 4575, B = 2635282, arrivals 123/131. -/
theorem cell2_arrivals :
    iter 123 2635282 = 1 ∧ iter 131 23717537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2635282 ↔ P 23717537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 130, value 2. -/
theorem cell2_meet : iter 130 2635282 = iter 130 23717537 := by
  decide +kernel
/-- Cell 3 at j = 571: u = 11 + 571*16 = 9147, B = 5268754, arrivals 189/189. -/
theorem cell3_arrivals :
    iter 189 5268754 = 1 ∧ iter 189 47418785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5268754 ↔ P 47418785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 69, value 36173. -/
theorem cell3_meet : iter 69 5268754 = iter 69 47418785 := by
  decide +kernel
/-- Cell 4 at j = 571: u = 19 + 571*32 = 18291, B = 10535698, arrivals 87/228. -/
theorem cell4_arrivals :
    iter 87 10535698 = 1 ∧ iter 228 94821281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10535698 ↔ P 94821281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 10535698 ≠ iter k 94821281 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 571: u = 3 + 571*64 = 36547, B = 21051154, arrivals 118/137. -/
theorem cell5_arrivals :
    iter 118 21051154 = 1 ∧ iter 137 189460385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21051154 ↔ P 189460385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 21051154 ≠ iter k 189460385 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 571: u = 99 + 571*128 = 73187, B = 42155794, arrivals 127/127. -/
theorem cell6_arrivals :
    iter 127 42155794 = 1 ∧ iter 127 379402145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42155794 ↔ P 379402145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 15210380. -/
theorem cell6_meet : iter 30 42155794 = iter 30 379402145 := by
  decide +kernel
/-- Cell 7 at j = 571: u = 35 + 571*256 = 146211, B = 84217618, arrivals 158/231. -/
theorem cell7_arrivals :
    iter 158 84217618 = 1 ∧ iter 231 757958561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84217618 ↔ P 757958561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 84217618 ≠ iter k 757958561 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 571: u = 419 + 571*512 = 292771, B = 168636178, arrivals 91/159. -/
theorem cell8_arrivals :
    iter 91 168636178 = 1 ∧ iter 159 1517725601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168636178 ↔ P 1517725601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 158, value 2. -/
theorem cell8_meet : iter 158 168636178 = iter 158 1517725601 := by
  decide +kernel
/-- Cell 9 at j = 571: u = 675 + 571*1024 = 585379, B = 337178386, arrivals 130/149. -/
theorem cell9_arrivals :
    iter 130 337178386 = 1 ∧ iter 149 3034605473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337178386 ↔ P 3034605473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 337178386 ≠ iter k 3034605473 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 571: u = 163 + 571*2048 = 1169571, B = 673672978, arrivals 104/93. -/
theorem cell10_arrivals :
    iter 104 673672978 = 1 ∧ iter 93 6063056801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 673672978 ↔ P 6063056801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 673672978 ≠ iter k 6063056801 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 571: u = 1187 + 571*4096 = 2340003, B = 1347841810, arrivals 140/124. -/
theorem cell11_arrivals :
    iter 140 1347841810 = 1 ∧ iter 124 12130576289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1347841810 ↔ P 12130576289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 139, value 2. -/
theorem cell11_meet : iter 139 1347841810 = iter 139 12130576289 := by
  decide +kernel
/-- Cell 12 at j = 571: u = 7331 + 571*8192 = 4684963, B = 2698538770, arrivals 171/198. -/
theorem cell12_arrivals :
    iter 171 2698538770 = 1 ∧ iter 198 24286848929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2698538770 ↔ P 24286848929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2698538770 ≠ iter k 24286848929 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 571: u = 3235 + 571*16384 = 9358499, B = 5390495506, arrivals 126/126. -/
theorem cell13_arrivals :
    iter 126 5390495506 = 1 ∧ iter 126 48514459553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5390495506 ↔ P 48514459553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 87, value 425. -/
theorem cell13_meet : iter 87 5390495506 = iter 87 48514459553 := by
  decide +kernel
/-- Cell 14 at j = 571: u = 11427 + 571*32768 = 18721955, B = 10783846162, arrivals 100/165. -/
theorem cell14_arrivals :
    iter 100 10783846162 = 1 ∧ iter 165 97054615457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10783846162 ↔ P 97054615457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 10783846162 ≠ iter k 97054615457 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 571: u = 27811 + 571*131072 = 74869923, B = 43125075730, arrivals 99/99. -/
theorem cell16_arrivals :
    iter 99 43125075730 = 1 ∧ iter 99 388125681569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43125075730 ↔ P 388125681569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 85377818. -/
theorem cell16_meet : iter 28 43125075730 = iter 28 388125681569 := by
  decide +kernel
/-- Cell 17 at j = 571: u = 224419 + 571*262144 = 149908643, B = 86347378450, arrivals 249/168. -/
theorem cell17_arrivals :
    iter 249 86347378450 = 1 ∧ iter 168 777126406049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86347378450 ↔ P 777126406049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 86347378450 ≠ iter k 777126406049 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 571: u = 93347 + 571*524288 = 299461795, B = 172489994002, arrivals 177/120. -/
theorem cell18_arrivals :
    iter 177 172489994002 = 1 ∧ iter 120 1552409946017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172489994002 ↔ P 1552409946017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 172489994002 ≠ iter k 1552409946017 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 571: u = 409824419 + 571*452984832 = 259064163491, B = 149220958170898, arrivals 255/236. -/
theorem cell28_arrivals :
    iter 255 149220958170898 = 1 ∧ iter 236 1342988623538081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149220958170898 ↔ P 1342988623538081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 149220958170898 ≠ iter k 1342988623538081 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 571: [0, 4, 5, 7, 9, 10, 12, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 657874 ≠ iter k 5920865 ∧
    iter k 10535698 ≠ iter k 94821281 ∧
    iter k 21051154 ≠ iter k 189460385 ∧
    iter k 84217618 ≠ iter k 757958561 ∧
    iter k 337178386 ≠ iter k 3034605473 ∧
    iter k 673672978 ≠ iter k 6063056801 ∧
    iter k 2698538770 ≠ iter k 24286848929 ∧
    iter k 10783846162 ≠ iter k 97054615457 ∧
    iter k 86347378450 ≠ iter k 777126406049 ∧
    iter k 172489994002 ≠ iter k 1552409946017 ∧
    iter k 149220958170898 ≠ iter k 1342988623538081 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ571

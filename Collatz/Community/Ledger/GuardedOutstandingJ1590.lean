set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1590.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1590, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1590 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1590.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1590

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










/-- Cell 0 at j = 1590: u = 0 + 1590*2 = 3180, B = 1831762, arrivals 75/140. -/
theorem cell0_arrivals :
    iter 75 1831762 = 1 ∧ iter 140 16485857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1831762 ↔ P 16485857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1831762 ≠ iter k 16485857 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1590: u = 1 + 1590*4 = 6361, B = 3664018, arrivals 44/114. -/
theorem cell1_arrivals :
    iter 44 3664018 = 1 ∧ iter 114 32976161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3664018 ↔ P 32976161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 113, value 2. -/
theorem cell1_meet : iter 113 3664018 = iter 113 32976161 := by
  decide +kernel
/-- Cell 2 at j = 1590: u = 7 + 1590*8 = 12727, B = 7330834, arrivals 77/99. -/
theorem cell2_arrivals :
    iter 77 7330834 = 1 ∧ iter 99 65977505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7330834 ↔ P 65977505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 98, value 2. -/
theorem cell2_meet : iter 98 7330834 = iter 98 65977505 := by
  decide +kernel
/-- Cell 3 at j = 1590: u = 11 + 1590*16 = 25451, B = 14659858, arrivals 78/219. -/
theorem cell3_arrivals :
    iter 78 14659858 = 1 ∧ iter 219 131938721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14659858 ↔ P 131938721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14659858 ≠ iter k 131938721 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1590: u = 19 + 1590*32 = 50899, B = 29317906, arrivals 155/174. -/
theorem cell4_arrivals :
    iter 155 29317906 = 1 ∧ iter 174 263861153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29317906 ↔ P 263861153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 29317906 ≠ iter k 263861153 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1590: u = 3 + 1590*64 = 101763, B = 58615570, arrivals 102/137. -/
theorem cell5_arrivals :
    iter 102 58615570 = 1 ∧ iter 137 527540129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58615570 ↔ P 527540129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 58615570 ≠ iter k 527540129 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1590: u = 99 + 1590*128 = 203619, B = 117284626, arrivals 119/119. -/
theorem cell6_arrivals :
    iter 119 117284626 = 1 ∧ iter 119 1055561633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117284626 ↔ P 1055561633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 57, value 502679. -/
theorem cell6_meet : iter 57 117284626 = iter 57 1055561633 := by
  decide +kernel
/-- Cell 7 at j = 1590: u = 35 + 1590*256 = 407075, B = 234475282, arrivals 261/147. -/
theorem cell7_arrivals :
    iter 261 234475282 = 1 ∧ iter 147 2110277537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234475282 ↔ P 2110277537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 260, value 2. -/
theorem cell7_meet : iter 260 234475282 = iter 260 2110277537 := by
  decide +kernel
/-- Cell 8 at j = 1590: u = 419 + 1590*512 = 814499, B = 469151506, arrivals 159/178. -/
theorem cell8_arrivals :
    iter 159 469151506 = 1 ∧ iter 178 4222363553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469151506 ↔ P 4222363553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 469151506 ≠ iter k 4222363553 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1590: u = 675 + 1590*1024 = 1628835, B = 938209042, arrivals 122/141. -/
theorem cell9_arrivals :
    iter 122 938209042 = 1 ∧ iter 141 8443881377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 938209042 ↔ P 8443881377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 938209042 ≠ iter k 8443881377 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1590: u = 163 + 1590*2048 = 3256483, B = 1875734290, arrivals 142/153. -/
theorem cell10_arrivals :
    iter 142 1875734290 = 1 ∧ iter 153 16881608609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1875734290 ↔ P 16881608609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1875734290 ≠ iter k 16881608609 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1590: u = 1187 + 1590*4096 = 6513827, B = 3751964434, arrivals 170/162. -/
theorem cell11_arrivals :
    iter 170 3751964434 = 1 ∧ iter 162 33767679905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3751964434 ↔ P 33767679905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 169, value 2. -/
theorem cell11_meet : iter 169 3751964434 = iter 169 33767679905 := by
  decide +kernel
/-- Cell 12 at j = 1590: u = 7331 + 1590*8192 = 13032611, B = 7506784018, arrivals 155/155. -/
theorem cell12_arrivals :
    iter 155 7506784018 = 1 ∧ iter 155 67561056161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7506784018 ↔ P 67561056161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 34, value 6269789. -/
theorem cell12_meet : iter 34 7506784018 = iter 34 67561056161 := by
  decide +kernel
/-- Cell 13 at j = 1590: u = 3235 + 1590*16384 = 26053795, B = 15006986002, arrivals 153/156. -/
theorem cell13_arrivals :
    iter 153 15006986002 = 1 ∧ iter 156 135062874017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15006986002 ↔ P 135062874017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15006986002 ≠ iter k 135062874017 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1590: u = 11427 + 1590*32768 = 52112547, B = 30016827154, arrivals 157/157. -/
theorem cell14_arrivals :
    iter 157 30016827154 = 1 ∧ iter 157 270151444385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30016827154 ↔ P 270151444385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 134, value 1154. -/
theorem cell14_meet : iter 134 30016827154 = iter 134 270151444385 := by
  decide +kernel
/-- Cell 16 at j = 1590: u = 27811 + 1590*131072 = 208432291, B = 120056999698, arrivals 129/175. -/
theorem cell16_arrivals :
    iter 129 120056999698 = 1 ∧ iter 175 1080512997281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120056999698 ↔ P 1080512997281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 174, value 2. -/
theorem cell16_meet : iter 174 120056999698 = iter 174 1080512997281 := by
  decide +kernel
/-- Cell 17 at j = 1590: u = 224419 + 1590*262144 = 417033379, B = 240211226386, arrivals 160/252. -/
theorem cell17_arrivals :
    iter 160 240211226386 = 1 ∧ iter 252 2161901037473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240211226386 ↔ P 2161901037473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 251, value 2. -/
theorem cell17_meet : iter 251 240211226386 = iter 251 2161901037473 := by
  decide +kernel
/-- Cell 18 at j = 1590: u = 93347 + 1590*524288 = 833711267, B = 480217689874, arrivals 131/234. -/
theorem cell18_arrivals :
    iter 131 480217689874 = 1 ∧ iter 234 4321959208865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480217689874 ↔ P 4321959208865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 480217689874 ≠ iter k 4321959208865 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1590: u = 409824419 + 1590*452984832 = 720655707299, B = 415097687404306, arrivals 185/185. -/
theorem cell28_arrivals :
    iter 185 415097687404306 = 1 ∧ iter 185 3735879186638753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415097687404306 ↔ P 3735879186638753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 56, value 4880922644. -/
theorem cell28_meet : iter 56 415097687404306 = iter 56 3735879186638753 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1590: [0, 3, 4, 5, 8, 9, 10, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1831762 ≠ iter k 16485857 ∧
    iter k 14659858 ≠ iter k 131938721 ∧
    iter k 29317906 ≠ iter k 263861153 ∧
    iter k 58615570 ≠ iter k 527540129 ∧
    iter k 469151506 ≠ iter k 4222363553 ∧
    iter k 938209042 ≠ iter k 8443881377 ∧
    iter k 1875734290 ≠ iter k 16881608609 ∧
    iter k 15006986002 ≠ iter k 135062874017 ∧
    iter k 480217689874 ≠ iter k 4321959208865 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1590

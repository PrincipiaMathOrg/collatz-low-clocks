set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2090.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2090, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2090 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2090.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2090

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










/-- Cell 0 at j = 2090: u = 0 + 2090*2 = 4180, B = 2407762, arrivals 96/96. -/
theorem cell0_arrivals :
    iter 96 2407762 = 1 ∧ iter 96 21669857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2407762 ↔ P 21669857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 58, value 1721. -/
theorem cell0_meet : iter 58 2407762 = iter 58 21669857 := by
  decide +kernel
/-- Cell 1 at j = 2090: u = 1 + 2090*4 = 8361, B = 4816018, arrivals 135/97. -/
theorem cell1_arrivals :
    iter 135 4816018 = 1 ∧ iter 97 43344161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4816018 ↔ P 43344161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 134, value 2. -/
theorem cell1_meet : iter 134 4816018 = iter 134 43344161 := by
  decide +kernel
/-- Cell 2 at j = 2090: u = 7 + 2090*8 = 16727, B = 9634834, arrivals 128/166. -/
theorem cell2_arrivals :
    iter 128 9634834 = 1 ∧ iter 166 86713505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9634834 ↔ P 86713505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 165, value 2. -/
theorem cell2_meet : iter 165 9634834 = iter 165 86713505 := by
  decide +kernel
/-- Cell 3 at j = 2090: u = 11 + 2090*16 = 33451, B = 19267858, arrivals 99/99. -/
theorem cell3_arrivals :
    iter 99 19267858 = 1 ∧ iter 99 173410721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19267858 ↔ P 173410721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 1831007. -/
theorem cell3_meet : iter 24 19267858 = iter 24 173410721 := by
  decide +kernel
/-- Cell 4 at j = 2090: u = 19 + 2090*32 = 66899, B = 38533906, arrivals 68/157. -/
theorem cell4_arrivals :
    iter 68 38533906 = 1 ∧ iter 157 346805153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38533906 ↔ P 346805153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 38533906 ≠ iter k 346805153 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2090: u = 3 + 2090*64 = 133763, B = 77047570, arrivals 69/69. -/
theorem cell5_arrivals :
    iter 69 77047570 = 1 ∧ iter 69 693428129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77047570 ↔ P 693428129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 343208. -/
theorem cell5_meet : iter 30 77047570 = iter 30 693428129 := by
  decide +kernel
/-- Cell 6 at j = 2090: u = 99 + 2090*128 = 267619, B = 154148626, arrivals 70/70. -/
theorem cell6_arrivals :
    iter 70 154148626 = 1 ∧ iter 70 1387337633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154148626 ↔ P 1387337633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 13020977. -/
theorem cell6_meet : iter 21 154148626 = iter 21 1387337633 := by
  decide +kernel
/-- Cell 7 at j = 2090: u = 35 + 2090*256 = 535075, B = 308203282, arrivals 160/103. -/
theorem cell7_arrivals :
    iter 160 308203282 = 1 ∧ iter 103 2773829537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308203282 ↔ P 2773829537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 308203282 ≠ iter k 2773829537 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2090: u = 419 + 2090*512 = 1070499, B = 616607506, arrivals 72/72. -/
theorem cell8_arrivals :
    iter 72 616607506 = 1 ∧ iter 72 5549467553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616607506 ↔ P 5549467553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 156255014. -/
theorem cell8_meet : iter 21 616607506 = iter 21 5549467553 := by
  decide +kernel
/-- Cell 9 at j = 2090: u = 675 + 2090*1024 = 2140835, B = 1233121042, arrivals 170/170. -/
theorem cell9_arrivals :
    iter 170 1233121042 = 1 ∧ iter 170 11098089377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1233121042 ↔ P 11098089377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 53, value 1043975. -/
theorem cell9_meet : iter 53 1233121042 = iter 53 11098089377 := by
  decide +kernel
/-- Cell 10 at j = 2090: u = 163 + 2090*2048 = 4280483, B = 2465558290, arrivals 125/174. -/
theorem cell10_arrivals :
    iter 125 2465558290 = 1 ∧ iter 174 22190024609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2465558290 ↔ P 22190024609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2465558290 ≠ iter k 22190024609 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2090: u = 1187 + 2090*4096 = 8561827, B = 4931612434, arrivals 248/107. -/
theorem cell11_arrivals :
    iter 248 4931612434 = 1 ∧ iter 107 44384511905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4931612434 ↔ P 44384511905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4931612434 ≠ iter k 44384511905 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2090: u = 7331 + 2090*8192 = 17128611, B = 9866080018, arrivals 173/192. -/
theorem cell12_arrivals :
    iter 173 9866080018 = 1 ∧ iter 192 88794720161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9866080018 ↔ P 88794720161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9866080018 ≠ iter k 88794720161 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2090: u = 3235 + 2090*16384 = 34245795, B = 19725578002, arrivals 166/212. -/
theorem cell13_arrivals :
    iter 166 19725578002 = 1 ∧ iter 212 177530202017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19725578002 ↔ P 177530202017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 211, value 2. -/
theorem cell13_meet : iter 211 19725578002 = iter 211 177530202017 := by
  decide +kernel
/-- Cell 14 at j = 2090: u = 11427 + 2090*32768 = 68496547, B = 39454011154, arrivals 175/232. -/
theorem cell14_arrivals :
    iter 175 39454011154 = 1 ∧ iter 232 355086100385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39454011154 ↔ P 355086100385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 39454011154 ≠ iter k 355086100385 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2090: u = 27811 + 2090*131072 = 273968291, B = 157805735698, arrivals 169/169. -/
theorem cell16_arrivals :
    iter 169 157805735698 = 1 ∧ iter 169 1420251621281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157805735698 ↔ P 1420251621281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 65900963. -/
theorem cell16_meet : iter 35 157805735698 = iter 35 1420251621281 := by
  decide +kernel
/-- Cell 17 at j = 2090: u = 224419 + 2090*262144 = 548105379, B = 315708698386, arrivals 254/181. -/
theorem cell17_arrivals :
    iter 254 315708698386 = 1 ∧ iter 181 2841378285473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315708698386 ↔ P 2841378285473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 315708698386 ≠ iter k 2841378285473 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2090: u = 93347 + 2090*524288 = 1095855267, B = 631212633874, arrivals 190/198. -/
theorem cell18_arrivals :
    iter 190 631212633874 = 1 ∧ iter 198 5680913704865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 631212633874 ↔ P 5680913704865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 197, value 2. -/
theorem cell18_meet : iter 197 631212633874 = iter 197 5680913704865 := by
  decide +kernel
/-- Cell 28 at j = 2090: u = 409824419 + 2090*452984832 = 947148123299, B = 545557319020306, arrivals 233/214. -/
theorem cell28_arrivals :
    iter 233 545557319020306 = 1 ∧ iter 214 4910015871182753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545557319020306 ↔ P 4910015871182753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 545557319020306 ≠ iter k 4910015871182753 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2090: [4, 7, 10, 11, 12, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 38533906 ≠ iter k 346805153 ∧
    iter k 308203282 ≠ iter k 2773829537 ∧
    iter k 2465558290 ≠ iter k 22190024609 ∧
    iter k 4931612434 ≠ iter k 44384511905 ∧
    iter k 9866080018 ≠ iter k 88794720161 ∧
    iter k 39454011154 ≠ iter k 355086100385 ∧
    iter k 315708698386 ≠ iter k 2841378285473 ∧
    iter k 545557319020306 ≠ iter k 4910015871182753 :=
  ⟨cell4_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2090

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2173.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2173, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2173 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2173.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2173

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










/-- Cell 0 at j = 2173: u = 0 + 2173*2 = 4346, B = 2503378, arrivals 61/207. -/
theorem cell0_arrivals :
    iter 61 2503378 = 1 ∧ iter 207 22530401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2503378 ↔ P 22530401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 206, value 2. -/
theorem cell0_meet : iter 206 2503378 = iter 206 22530401 := by
  decide +kernel
/-- Cell 1 at j = 2173: u = 1 + 2173*4 = 8693, B = 5007250, arrivals 62/92. -/
theorem cell1_arrivals :
    iter 62 5007250 = 1 ∧ iter 92 45065249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5007250 ↔ P 45065249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 91, value 2. -/
theorem cell1_meet : iter 91 5007250 = iter 91 45065249 := by
  decide +kernel
/-- Cell 2 at j = 2173: u = 7 + 2173*8 = 17391, B = 10017298, arrivals 93/125. -/
theorem cell2_arrivals :
    iter 93 10017298 = 1 ∧ iter 125 90155681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10017298 ↔ P 90155681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 124, value 2. -/
theorem cell2_meet : iter 124 10017298 = iter 124 90155681 := by
  decide +kernel
/-- Cell 3 at j = 2173: u = 11 + 2173*16 = 34779, B = 20032786, arrivals 80/126. -/
theorem cell3_arrivals :
    iter 80 20032786 = 1 ∧ iter 126 180295073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20032786 ↔ P 180295073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 125, value 2. -/
theorem cell3_meet : iter 125 20032786 = iter 125 180295073 := by
  decide +kernel
/-- Cell 4 at j = 2173: u = 19 + 2173*32 = 69555, B = 40063762, arrivals 130/111. -/
theorem cell4_arrivals :
    iter 130 40063762 = 1 ∧ iter 111 360573857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40063762 ↔ P 360573857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 40063762 ≠ iter k 360573857 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2173: u = 3 + 2173*64 = 139075, B = 80107282, arrivals 193/82. -/
theorem cell5_arrivals :
    iter 193 80107282 = 1 ∧ iter 82 720965537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80107282 ↔ P 720965537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 80107282 ≠ iter k 720965537 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2173: u = 99 + 2173*128 = 278243, B = 160268050, arrivals 129/129. -/
theorem cell6_arrivals :
    iter 129 160268050 = 1 ∧ iter 129 1442412449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160268050 ↔ P 1442412449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 10153415. -/
theorem cell6_meet : iter 23 160268050 = iter 23 1442412449 := by
  decide +kernel
/-- Cell 7 at j = 2173: u = 35 + 2173*256 = 556323, B = 320442130, arrivals 160/141. -/
theorem cell7_arrivals :
    iter 160 320442130 = 1 ∧ iter 141 2883979169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320442130 ↔ P 2883979169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 320442130 ≠ iter k 2883979169 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2173: u = 419 + 2173*512 = 1112995, B = 641085202, arrivals 142/99. -/
theorem cell8_arrivals :
    iter 142 641085202 = 1 ∧ iter 99 5769766817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 641085202 ↔ P 5769766817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 641085202 ≠ iter k 5769766817 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2173: u = 675 + 2173*1024 = 2225827, B = 1282076434, arrivals 132/132. -/
theorem cell9_arrivals :
    iter 132 1282076434 = 1 ∧ iter 132 11538687905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1282076434 ↔ P 11538687905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 38, value 1806995. -/
theorem cell9_meet : iter 38 1282076434 = iter 38 11538687905 := by
  decide +kernel
/-- Cell 10 at j = 2173: u = 163 + 2173*2048 = 4450467, B = 2563469074, arrivals 190/190. -/
theorem cell10_arrivals :
    iter 190 2563469074 = 1 ∧ iter 190 23071221665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2563469074 ↔ P 23071221665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 80, value 232019. -/
theorem cell10_meet : iter 80 2563469074 = iter 80 23071221665 := by
  decide +kernel
/-- Cell 11 at j = 2173: u = 1187 + 2173*4096 = 8901795, B = 5127434002, arrivals 202/202. -/
theorem cell11_arrivals :
    iter 202 5127434002 = 1 ∧ iter 202 46146906017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5127434002 ↔ P 46146906017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 154170596. -/
theorem cell11_meet : iter 32 5127434002 = iter 32 46146906017 := by
  decide +kernel
/-- Cell 12 at j = 2173: u = 7331 + 2173*8192 = 17808547, B = 10257723154, arrivals 103/203. -/
theorem cell12_arrivals :
    iter 103 10257723154 = 1 ∧ iter 203 92319508385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10257723154 ↔ P 92319508385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 202, value 2. -/
theorem cell12_meet : iter 202 10257723154 = iter 202 92319508385 := by
  decide +kernel
/-- Cell 13 at j = 2173: u = 3235 + 2173*16384 = 35605667, B = 20508864274, arrivals 220/277. -/
theorem cell13_arrivals :
    iter 220 20508864274 = 1 ∧ iter 277 184579778465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20508864274 ↔ P 184579778465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20508864274 ≠ iter k 184579778465 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2173: u = 11427 + 2173*32768 = 71216291, B = 41020583698, arrivals 232/232. -/
theorem cell14_arrivals :
    iter 232 41020583698 = 1 ∧ iter 232 369185253281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41020583698 ↔ P 369185253281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 172, value 182. -/
theorem cell14_meet : iter 172 41020583698 = iter 172 369185253281 := by
  decide +kernel
/-- Cell 16 at j = 2173: u = 27811 + 2173*131072 = 284847267, B = 164072025874, arrivals 169/280. -/
theorem cell16_arrivals :
    iter 169 164072025874 = 1 ∧ iter 280 1476648232865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164072025874 ↔ P 1476648232865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 164072025874 ≠ iter k 1476648232865 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2173: u = 224419 + 2173*262144 = 569863331, B = 328241278738, arrivals 178/140. -/
theorem cell17_arrivals :
    iter 178 328241278738 = 1 ∧ iter 140 2954171508641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328241278738 ↔ P 2954171508641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 177, value 2. -/
theorem cell17_meet : iter 177 328241278738 = iter 177 2954171508641 := by
  decide +kernel
/-- Cell 18 at j = 2173: u = 93347 + 2173*524288 = 1139371171, B = 656277794578, arrivals 206/225. -/
theorem cell18_arrivals :
    iter 206 656277794578 = 1 ∧ iter 225 5906500151201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 656277794578 ↔ P 5906500151201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 656277794578 ≠ iter k 5906500151201 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2173: u = 409824419 + 2173*452984832 = 984745864355, B = 567213617868562, arrivals 114/241. -/
theorem cell28_arrivals :
    iter 114 567213617868562 = 1 ∧ iter 241 5104922560817057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567213617868562 ↔ P 5104922560817057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 567213617868562 ≠ iter k 5104922560817057 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2173: [4, 5, 7, 8, 13, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 40063762 ≠ iter k 360573857 ∧
    iter k 80107282 ≠ iter k 720965537 ∧
    iter k 320442130 ≠ iter k 2883979169 ∧
    iter k 641085202 ≠ iter k 5769766817 ∧
    iter k 20508864274 ≠ iter k 184579778465 ∧
    iter k 164072025874 ≠ iter k 1476648232865 ∧
    iter k 656277794578 ≠ iter k 5906500151201 ∧
    iter k 567213617868562 ≠ iter k 5104922560817057 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2173

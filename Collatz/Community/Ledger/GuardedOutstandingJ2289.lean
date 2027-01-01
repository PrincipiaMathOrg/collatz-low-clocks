set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2289.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2289, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2289 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2289.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2289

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










/-- Cell 0 at j = 2289: u = 0 + 2289*2 = 4578, B = 2637010, arrivals 99/96. -/
theorem cell0_arrivals :
    iter 99 2637010 = 1 ∧ iter 96 23733089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2637010 ↔ P 23733089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2637010 ≠ iter k 23733089 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2289: u = 1 + 2289*4 = 9157, B = 5274514, arrivals 51/143. -/
theorem cell1_arrivals :
    iter 51 5274514 = 1 ∧ iter 143 47470625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5274514 ↔ P 47470625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 142, value 2. -/
theorem cell1_meet : iter 142 5274514 = iter 142 47470625 := by
  decide +kernel
/-- Cell 2 at j = 2289: u = 7 + 2289*8 = 18319, B = 10551826, arrivals 171/87. -/
theorem cell2_arrivals :
    iter 171 10551826 = 1 ∧ iter 87 94966433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10551826 ↔ P 94966433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 170, value 2. -/
theorem cell2_meet : iter 170 10551826 = iter 170 94966433 := by
  decide +kernel
/-- Cell 3 at j = 2289: u = 11 + 2289*16 = 36635, B = 21101842, arrivals 88/88. -/
theorem cell3_arrivals :
    iter 88 21101842 = 1 ∧ iter 88 189916577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21101842 ↔ P 189916577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 40, value 200756. -/
theorem cell3_meet : iter 40 21101842 = iter 40 189916577 := by
  decide +kernel
/-- Cell 4 at j = 2289: u = 19 + 2289*32 = 73267, B = 42201874, arrivals 119/146. -/
theorem cell4_arrivals :
    iter 119 42201874 = 1 ∧ iter 146 379816865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42201874 ↔ P 379816865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 42201874 ≠ iter k 379816865 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2289: u = 3 + 2289*64 = 146499, B = 84383506, arrivals 104/193. -/
theorem cell5_arrivals :
    iter 104 84383506 = 1 ∧ iter 193 759451553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84383506 ↔ P 759451553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 84383506 ≠ iter k 759451553 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2289: u = 99 + 2289*128 = 293091, B = 168820498, arrivals 148/175. -/
theorem cell6_arrivals :
    iter 148 168820498 = 1 ∧ iter 175 1519384481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168820498 ↔ P 1519384481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 168820498 ≠ iter k 1519384481 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2289: u = 35 + 2289*256 = 586019, B = 337547026, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 337547026 = 1 ∧ iter 122 3037923233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337547026 ↔ P 3037923233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 50689226. -/
theorem cell7_meet : iter 17 337547026 = iter 17 3037923233 := by
  decide +kernel
/-- Cell 8 at j = 2289: u = 419 + 2289*512 = 1172387, B = 675294994, arrivals 139/139. -/
theorem cell8_arrivals :
    iter 139 675294994 = 1 ∧ iter 139 6077654945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 675294994 ↔ P 6077654945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 57042353. -/
theorem cell8_meet : iter 21 675294994 = iter 21 6077654945 := by
  decide +kernel
/-- Cell 9 at j = 2289: u = 675 + 2289*1024 = 2344611, B = 1350496018, arrivals 124/124. -/
theorem cell9_arrivals :
    iter 124 1350496018 = 1 ∧ iter 124 12154464161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1350496018 ↔ P 12154464161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 57038384. -/
theorem cell9_meet : iter 22 1350496018 = iter 22 12154464161 := by
  decide +kernel
/-- Cell 10 at j = 2289: u = 163 + 2289*2048 = 4688035, B = 2700308242, arrivals 109/109. -/
theorem cell10_arrivals :
    iter 109 2700308242 = 1 ∧ iter 109 24302774177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2700308242 ↔ P 24302774177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 87, value 1910. -/
theorem cell10_meet : iter 87 2700308242 = iter 87 24302774177 := by
  decide +kernel
/-- Cell 11 at j = 2289: u = 1187 + 2289*4096 = 9376931, B = 5401112338, arrivals 110/180. -/
theorem cell11_arrivals :
    iter 110 5401112338 = 1 ∧ iter 180 48610011041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5401112338 ↔ P 48610011041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 179, value 2. -/
theorem cell11_meet : iter 179 5401112338 = iter 179 48610011041 := by
  decide +kernel
/-- Cell 12 at j = 2289: u = 7331 + 2289*8192 = 18758819, B = 10805079826, arrivals 143/181. -/
theorem cell12_arrivals :
    iter 143 10805079826 = 1 ∧ iter 181 97245718433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10805079826 ↔ P 97245718433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 180, value 2. -/
theorem cell12_meet : iter 180 10805079826 = iter 180 97245718433 := by
  decide +kernel
/-- Cell 13 at j = 2289: u = 3235 + 2289*16384 = 37506211, B = 21603577618, arrivals 112/228. -/
theorem cell13_arrivals :
    iter 112 21603577618 = 1 ∧ iter 228 194432198561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21603577618 ↔ P 194432198561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 227, value 2. -/
theorem cell13_meet : iter 227 21603577618 = iter 227 194432198561 := by
  decide +kernel
/-- Cell 14 at j = 2289: u = 11427 + 2289*32768 = 75017379, B = 43210010386, arrivals 113/145. -/
theorem cell14_arrivals :
    iter 113 43210010386 = 1 ∧ iter 145 388890093473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43210010386 ↔ P 388890093473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 144, value 2. -/
theorem cell14_meet : iter 144 43210010386 = iter 144 388890093473 := by
  decide +kernel
/-- Cell 16 at j = 2289: u = 27811 + 2289*131072 = 300051619, B = 172829732626, arrivals 158/345. -/
theorem cell16_arrivals :
    iter 158 172829732626 = 1 ∧ iter 345 1555467593633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172829732626 ↔ P 1555467593633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 172829732626 ≠ iter k 1555467593633 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2289: u = 224419 + 2289*262144 = 600272035, B = 345756692242, arrivals 159/148. -/
theorem cell17_arrivals :
    iter 159 345756692242 = 1 ∧ iter 148 3111810230177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345756692242 ↔ P 3111810230177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 345756692242 ≠ iter k 3111810230177 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2289: u = 93347 + 2289*524288 = 1200188579, B = 691308621586, arrivals 149/149. -/
theorem cell18_arrivals :
    iter 149 691308621586 = 1 ∧ iter 149 6221777594273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 691308621586 ↔ P 6221777594273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 100, value 130502. -/
theorem cell18_meet : iter 100 691308621586 = iter 100 6221777594273 := by
  decide +kernel
/-- Cell 28 at j = 2289: u = 409824419 + 2289*452984832 = 1037292104867, B = 597480252403474, arrivals 295/352. -/
theorem cell28_arrivals :
    iter 295 597480252403474 = 1 ∧ iter 352 5377322271631265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597480252403474 ↔ P 5377322271631265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 597480252403474 ≠ iter k 5377322271631265 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2289: [0, 4, 5, 6, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2637010 ≠ iter k 23733089 ∧
    iter k 42201874 ≠ iter k 379816865 ∧
    iter k 84383506 ≠ iter k 759451553 ∧
    iter k 168820498 ≠ iter k 1519384481 ∧
    iter k 172829732626 ≠ iter k 1555467593633 ∧
    iter k 345756692242 ≠ iter k 3111810230177 ∧
    iter k 597480252403474 ≠ iter k 5377322271631265 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2289

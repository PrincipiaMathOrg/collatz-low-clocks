set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3646.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3646, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3646 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3646.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3646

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










/-- Cell 0 at j = 3646: u = 0 + 3646*2 = 7292, B = 4200274, arrivals 87/119. -/
theorem cell0_arrivals :
    iter 87 4200274 = 1 ∧ iter 119 37802465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4200274 ↔ P 37802465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 118, value 2. -/
theorem cell0_meet : iter 118 4200274 = iter 118 37802465 := by
  decide +kernel
/-- Cell 1 at j = 3646: u = 1 + 3646*4 = 14585, B = 8401042, arrivals 104/158. -/
theorem cell1_arrivals :
    iter 104 8401042 = 1 ∧ iter 158 75609377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8401042 ↔ P 75609377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 157, value 2. -/
theorem cell1_meet : iter 157 8401042 = iter 157 75609377 := by
  decide +kernel
/-- Cell 2 at j = 3646: u = 7 + 3646*8 = 29175, B = 16804882, arrivals 170/89. -/
theorem cell2_arrivals :
    iter 170 16804882 = 1 ∧ iter 89 151243937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16804882 ↔ P 151243937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16804882 ≠ iter k 151243937 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3646: u = 11 + 3646*16 = 58347, B = 33607954, arrivals 160/90. -/
theorem cell3_arrivals :
    iter 160 33607954 = 1 ∧ iter 90 302471585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33607954 ↔ P 302471585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 33607954 = iter 159 302471585 := by
  decide +kernel
/-- Cell 4 at j = 3646: u = 19 + 3646*32 = 116691, B = 67214098, arrivals 161/123. -/
theorem cell4_arrivals :
    iter 161 67214098 = 1 ∧ iter 123 604926881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67214098 ↔ P 604926881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 160, value 2. -/
theorem cell4_meet : iter 160 67214098 = iter 160 604926881 := by
  decide +kernel
/-- Cell 5 at j = 3646: u = 3 + 3646*64 = 233347, B = 134407954, arrivals 97/124. -/
theorem cell5_arrivals :
    iter 97 134407954 = 1 ∧ iter 124 1209671585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134407954 ↔ P 1209671585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 134407954 ≠ iter k 1209671585 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3646: u = 99 + 3646*128 = 466787, B = 268869394, arrivals 93/177. -/
theorem cell6_arrivals :
    iter 93 268869394 = 1 ∧ iter 177 2419824545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268869394 ↔ P 2419824545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 176, value 2. -/
theorem cell6_meet : iter 176 268869394 = iter 176 2419824545 := by
  decide +kernel
/-- Cell 7 at j = 3646: u = 35 + 3646*256 = 933411, B = 537644818, arrivals 175/110. -/
theorem cell7_arrivals :
    iter 175 537644818 = 1 ∧ iter 110 4838803361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537644818 ↔ P 4838803361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 537644818 ≠ iter k 4838803361 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3646: u = 419 + 3646*512 = 1867171, B = 1075490578, arrivals 222/222. -/
theorem cell8_arrivals :
    iter 222 1075490578 = 1 ∧ iter 222 9679415201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1075490578 ↔ P 9679415201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 121129310. -/
theorem cell8_meet : iter 19 1075490578 = iter 19 9679415201 := by
  decide +kernel
/-- Cell 9 at j = 3646: u = 675 + 3646*1024 = 3734179, B = 2150887186, arrivals 158/128. -/
theorem cell9_arrivals :
    iter 158 2150887186 = 1 ∧ iter 128 19357984673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2150887186 ↔ P 19357984673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 2150887186 = iter 157 19357984673 := by
  decide +kernel
/-- Cell 10 at j = 3646: u = 163 + 3646*2048 = 7467171, B = 4301090578, arrivals 97/205. -/
theorem cell10_arrivals :
    iter 97 4301090578 = 1 ∧ iter 205 38709815201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4301090578 ↔ P 38709815201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 204, value 2. -/
theorem cell10_meet : iter 204 4301090578 = iter 204 38709815201 := by
  decide +kernel
/-- Cell 11 at j = 3646: u = 1187 + 3646*4096 = 14935203, B = 8602677010, arrivals 98/98. -/
theorem cell11_arrivals :
    iter 98 8602677010 = 1 ∧ iter 98 77424093089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8602677010 ↔ P 77424093089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 60, value 56900. -/
theorem cell11_meet : iter 60 8602677010 = iter 60 77424093089 := by
  decide +kernel
/-- Cell 12 at j = 3646: u = 7331 + 3646*8192 = 29875363, B = 17208209170, arrivals 169/169. -/
theorem cell12_arrivals :
    iter 169 17208209170 = 1 ∧ iter 169 154873882529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17208209170 ↔ P 154873882529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 143, value 314. -/
theorem cell12_meet : iter 143 17208209170 = iter 143 154873882529 := by
  decide +kernel
/-- Cell 13 at j = 3646: u = 3235 + 3646*16384 = 59739299, B = 34409836306, arrivals 227/208. -/
theorem cell13_arrivals :
    iter 227 34409836306 = 1 ∧ iter 208 309688526753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34409836306 ↔ P 309688526753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34409836306 ≠ iter k 309688526753 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3646: u = 11427 + 3646*32768 = 119483555, B = 68822527762, arrivals 106/209. -/
theorem cell14_arrivals :
    iter 106 68822527762 = 1 ∧ iter 209 619402749857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68822527762 ↔ P 619402749857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 68822527762 ≠ iter k 619402749857 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3646: u = 27811 + 3646*131072 = 477916323, B = 275279802130, arrivals 184/165. -/
theorem cell16_arrivals :
    iter 184 275279802130 = 1 ∧ iter 165 2477518219169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275279802130 ↔ P 2477518219169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 275279802130 ≠ iter k 2477518219169 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3646: u = 224419 + 3646*262144 = 956001443, B = 550656831250, arrivals 128/231. -/
theorem cell17_arrivals :
    iter 128 550656831250 = 1 ∧ iter 231 4955911481249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550656831250 ↔ P 4955911481249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 550656831250 ≠ iter k 4955911481249 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3646: u = 93347 + 3646*524288 = 1911647395, B = 1101108899602, arrivals 213/213. -/
theorem cell18_arrivals :
    iter 213 1101108899602 = 1 ∧ iter 213 9909980096417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1101108899602 ↔ P 9909980096417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 41, value 581974949. -/
theorem cell18_meet : iter 41 1101108899602 = iter 41 9909980096417 := by
  decide +kernel
/-- Cell 28 at j = 3646: u = 409824419 + 3646*452984832 = 1651992521891, B = 951547692609298, arrivals 191/191. -/
theorem cell28_arrivals :
    iter 191 951547692609298 = 1 ∧ iter 191 8563929233483681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 951547692609298 ↔ P 8563929233483681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 97, value 657074. -/
theorem cell28_meet : iter 97 951547692609298 = iter 97 8563929233483681 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3646: [2, 5, 7, 13, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16804882 ≠ iter k 151243937 ∧
    iter k 134407954 ≠ iter k 1209671585 ∧
    iter k 537644818 ≠ iter k 4838803361 ∧
    iter k 34409836306 ≠ iter k 309688526753 ∧
    iter k 68822527762 ≠ iter k 619402749857 ∧
    iter k 275279802130 ≠ iter k 2477518219169 ∧
    iter k 550656831250 ≠ iter k 4955911481249 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3646

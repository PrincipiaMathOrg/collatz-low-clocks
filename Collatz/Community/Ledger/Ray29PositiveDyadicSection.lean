import Collatz.Community.Ledger.Ray40IntervalGeometry
import Collatz.Community.Ledger.Ray29TwoPortSection
import Collatz.Community.Ledger.Row314SignStart
import Collatz.Community.Ledger.Row314SignBudget
import Collatz.Community.Ledger.Row314UnitContacts

namespace CollatzConjecture.Ray29PositiveDyadicSection
open Ray29TwoPortSection (buyer)
open Row314CriticalOriginal (old L)
open Row314CriticalTransfer (Inv)
open Row314PositiveFloor (line)
open Row314CommonRank (Below)
set_option maxRecDepth 60000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 4096

abbrev head (t : ℕ) := 1426592066453 + 847288609443*t

private def run : ℕ → ℕ → ℕ
  | 0, x => x
  | h+1, x => run h (if x % 2 = 0 then x/2 else (3*x+1)/2)

private theorem run_eq (h x : ℕ) : run h x = shortcutStep^[h] x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    rw [run, ih, Function.iterate_succ_apply]
    simp only [shortcutStep, Nat.even_iff]

private theorem affine (h c s a b : ℕ) (div : 2^h ∣ s)
    (first : run h c = a) (second : run h (c+s) = a+b) (v : ℕ) :
    shortcutStep^[h] (c+s*v) = a+b*v := by
  obtain ⟨d, rfl⟩ := div
  rw [run_eq] at first second
  rw [shortcutIterate_add_pow, first] at second
  rw [Nat.mul_assoc, shortcutIterate_add_pow, first, ← Nat.mul_assoc,
    Nat.add_left_cancel second]

/-- The ordinary 39th iterates of the original lower and upper. -/
theorem contacts {t m : ℕ} (cell : head t = 2^15*m) :
    shortcutStep^[39] (buyer t) = m ∧ shortcutStep^[39] (9*buyer t-1) = m+1 := by
  change 1426592066453+847288609443*t=32768*m at cell
  let v := t / 32768
  have r : t % 32768 = 5017 := by
    have eq := congrArg (fun x : ℕ => (22795*x) % 32768) cell
    simp only [Nat.mul_add, ← Nat.mul_assoc] at eq
    omega
  have ti : t = 5017+32768*v := by dsimp [v]; omega
  have mi : m = 129769090138+847288609443*v := by omega
  have low : buyer t = 14915696038657426 + 97387593162817536*v := by unfold buyer; omega
  have up : 9*buyer t-1 = 134241264347916833 + 876488338465357824*v := by unfold buyer; omega
  constructor
  · rw [low, mi]; exact affine 39 _ _ _ _ (by decide) (by decide +kernel) (by decide +kernel) v
  · rw [up, mi]
    convert affine 39 134241264347916833 876488338465357824 129769090139 847288609443
      (by decide) (by decide +kernel) (by decide +kernel) v using 1
    omega

private theorem halvings {P : ℕ → Prop} (inv : Inv P) (k w : ℕ) : P (2^k*w) ↔ P w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : shortcutStep (2*(2^k*w)) = 2^k*w := by
      simp only [shortcutStep, Nat.even_iff]
      simp
    rw [pow_succ', Nat.mul_assoc]
    exact (inv _).trans ((Iff.of_eq (congrArg P e)).trans ih)

private theorem even_iterate (k w : ℕ) : shortcutStep^[k] (2^k*w) = w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Nat.mul_assoc, Function.iterate_succ_apply]
    have e : shortcutStep (2*(2^k*w)) = 2^k*w := by
      simp only [shortcutStep, Nat.even_iff]
      simp
    rw [e, ih]

/-- Both visits occur at the same ordinary clock and cost no prior comparisons. -/
theorem even_heads {t j w : ℕ} (folded : head t = 2^(15+2*j)*w) :
    shortcutStep^[39+2*j] (buyer t) = w ∧
    shortcutStep^[39+2*j] (9*buyer t-1) = 1+3^j*w := by
  have pre : head t = 2^15*(2^(2*j)*w) := by rw [folded, pow_add, Nat.mul_assoc]
  have pair := contacts pre
  have odd_head : shortcutStep^[2*j] (2^(2*j)*w+1) = 1+3^j*w := by
    cases j with
    | zero => simp [Nat.add_comm]
    | succ j =>
      have e := (Ray40IntervalGeometry.terminal_arms (Nat.succ_pos j) w).1
      have addr : 2^(2*(j+1))*w+1 = 1+4^(j+1)*w := by rw [pow_mul]; exact Nat.add_comm _ _
      rw [addr]
      exact e
  rw [show 39+2*j = 2*j+39 by omega, Function.iterate_add_apply, Function.iterate_add_apply,
      pair.1, pair.2, even_iterate, odd_head]
  exact ⟨rfl,rfl⟩

/-- The genuine SignBudget interval can use an independent Pool at any sufficient price. -/
theorem variable_wallet {P : ℕ → Prop} (inv : Inv P) {t j w R : ℕ}
    (folded : head t = 2^(15+2*j)*w) (pool : Row314PositiveFloor.Pool P R)
    (cap : 6*(Row314SignBudget.fee*(1+3^j*w)) ≤ 7*R) :
    (P (buyer t) ↔ P 1) ∧ (P (9*buyer t-1) ↔ P 1) := by
  have wp : 0 < w := by
    by_contra! z
    have e : w=0 := by omega
    simp [head,e] at folded
  have unit : w%3 ≠ 0 := by
    intro bad
    have x : (2^(15+2*j)*w)%3=0 := by rw [Nat.mul_mod, bad]; simp
    have y : head t % 3 = 2 := by unfold head; omega
    rw [folded, x] at y
    contradiction
  have unitHi : (1+3^j*w)%3 ≠ 0 := by
    cases j with
    | zero =>
      change head t=32768*w at folded
      change (1+1*w)%3 ≠ 0
      unfold head at folded
      omega
    | succ j =>
      rw [pow_succ', Nat.mul_assoc]
      omega
  have bound : w ≤ 1+3^j*w := by
    have e := Nat.le_mul_of_pos_left w (Nat.pow_pos (by decide : 0 < 3) (n:=j))
    omega
  have a := Row314SignBudget.interval inv pool wp unit
    ((Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left Row314SignBudget.fee bound)).trans cap)
  have b := Row314SignBudget.interval inv pool (show 0 < 1+3^j*w by omega) unitHi cap
  have pair := even_heads folded
  exact ⟨(line inv (39+2*j) _).trans ((Iff.of_eq (congrArg P pair.1)).trans a),
    (line inv (39+2*j) _).trans ((Iff.of_eq (congrArg P pair.2)).trans b)⟩


/-- Stop at the intermediate ordinary clock and use the same independent Pool for both charges. -/
theorem split_wallet {P : ℕ → Prop} (inv : Inv P) {t a i w R : ℕ}
    (wp : 0 < w) (hi : 65 ≤ i) (folded : head t = 2^(15+2*(a+i))*w)
    (pool : Row314PositiveFloor.Pool P R) (signCap : L*(2^(2*i+1)*(3^a*w)) ≤ R)
    (intervalCap : 6*(Row314SignBudget.fee*(1+3^(65+a)*w)) ≤ 7*R) :
    (P (buyer t) ↔ P 1) ∧ (P (9*buyer t-1) ↔ P 1) := by
  have pre : head t = 2^(15+2*a)*(4^i*w) := by
    rw [folded, show 15+2*(a+i)=15+2*a+2*i by omega, pow_add 2 (15+2*a), pow_mul]
    rw [Nat.mul_assoc]
    rfl
  have both := even_heads pre
  have unit : w%3 ≠ 0 := by
    intro bad
    have x : (2^(15+2*(a+i))*w)%3=0 := by rw [Nat.mul_mod,bad]; simp
    have y : head t % 3 = 2 := by unfold head; omega
    rw [folded,x] at y
    contradiction
  have unitHi : (1+3^(65+a)*w)%3 ≠ 0 := by
    rw [show 65+a = (64+a)+1 by omega, pow_succ', Nat.mul_assoc]
    omega
  have bound : w ≤ 1+3^(65+a)*w := by
    have e := Nat.le_mul_of_pos_left w (Nat.pow_pos (by decide : 0 < 3) (n:=65+a))
    omega
  have left := Row314SignBudget.interval inv pool wp unit
    ((Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left Row314SignBudget.fee bound)).trans intervalCap)
  have right := Row314SignBudget.interval inv pool (show 0 < 1+3^(65+a)*w by omega) unitHi intervalCap
  have pos := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3) (n:=a)) wp
  have sign := Row314SignStart.positive inv pool pos (show 130 ≤ 2*i by omega) signCap
  have lo : P (4^i*w) ↔ P w := by simpa only [pow_mul, show (2:ℕ)^2=4 by decide] using halvings inv (2*i) w
  have hi0 : (1+3^a*(4^i*w))=1+2^(2*i)*(3^a*w) := by rw [pow_mul]; ring
  have hi1 : 1+3^65*(3^a*w)=1+3^(65+a)*w := by rw [pow_add]; ring
  exact ⟨(line inv (39+2*a) _).trans ((Iff.of_eq (congrArg P both.1)).trans (lo.trans left)),
    (line inv (39+2*a) _).trans ((Iff.of_eq (congrArg P (both.2.trans hi0))).trans
      (sign.trans ((Iff.of_eq (congrArg P hi1)).trans right)))⟩

/-- The two costs balance at i = 386. The sign tariff alone covers the final interval. -/
theorem split386_exact {P : ℕ → Prop} (inv : Inv P) {t a w R : ℕ} (wp : 0 < w)
    (folded : head t = 2^(15+2*(a+386))*w) (pool : Row314PositiveFloor.Pool P R)
    (room : L*(2^773*(3^a*w)) ≤ R) :
    (P (buyer t) ↔ P 1) ∧ (P (9*buyer t-1) ↔ P 1) := by
  apply split_wallet inv wp (show 65 ≤ 386 by decide) folded pool room
  have num : (6:ℕ)*2^669*(1+3^65) ≤ 7*2^773 := by decide +kernel
  have pos := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3) (n:=a)) wp
  have unitBound : 1+3^65*(3^a*w) ≤ (1+3^65)*(3^a*w) := by omega
  rw [Row314SignBudget.price.2.2]
  calc
    _ = L*((6*2^669)*(1+3^65*(3^a*w))) := by rw [pow_add]; ring
    _ ≤ L*((6*2^669)*((1+3^65)*(3^a*w))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ unitBound)
    _ = L*((6*2^669*(1+3^65))*(3^a*w)) := by ring
    _ ≤ L*((7*2^773)*(3^a*w)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ num)
    _ = 7*(L*(2^773*(3^a*w))) := by ring
    _ ≤ 7*R := Nat.mul_le_mul_left _ room

/-- A sufficient price in terms of the uncut terminal 3^(a+386)*w. -/
theorem split386 {P : ℕ → Prop} (inv : Inv P) {t a w R : ℕ} (wp : 0 < w)
    (folded : head t = 2^(15+2*(a+386))*w) (pool : Row314PositiveFloor.Pool P R)
    (room : L*(2^162*(3^(a+386)*w)) ≤ R) :
    (P (buyer t) ↔ P 1) ∧ (P (9*buyer t-1) ↔ P 1) := by
  apply split386_exact inv wp folded pool
  have num : (2:ℕ)^773 ≤ 2^162*3^386 := by decide +kernel
  apply le_trans _ room
  calc
    _ ≤ L*((2^162*3^386)*(3^a*w)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ num)
    _ = _ := by rw [pow_add]; ring

private theorem section_size (t : ℕ) : 7*head t ≤ 2*buyer t := by unfold head buyer; omega

/-- The Pool here comes solely from the original buyer's Below. -/
theorem targets {P : ℕ → Prop} (inv : Inv P) {t k w : ℕ} (wp : 0 < w) (lo : 130 ≤ k)
    (folded : head t = 2^(15+k)*w) (below : Below old P (buyer t)) :
    (P (buyer t) ↔ P w) ∧ (P (9*buyer t-1) ↔ P (1+3^65*w)) := by
  have cell : head t = 2^15*(2^k*w) := by rw [folded, pow_add, Nat.mul_assoc]
  have both := contacts cell
  have room : 2^(k+1)*w ≤ buyer t := by
    have size := section_size t
    rw [cell] at size
    rw [pow_succ', Nat.mul_assoc]
    omega
  have priced : L*(2^(k+1)*w) ≤ old (buyer t) := by
    rw [show old (buyer t) = L*buyer t from Row314UnitContacts.price29 t]
    exact Nat.mul_le_mul_left _ room
  have pool : Row314PositiveFloor.Pool P (old (buyer t)) := below
  have right := Row314SignStart.positive inv pool wp lo priced
  exact ⟨(line inv 39 _).trans ((Iff.of_eq (congrArg P both.1)).trans (halvings inv k w)),
    (line inv 39 _).trans ((Iff.of_eq (congrArg P both.2)).trans
      (by simpa only [Nat.add_comm 1] using right))⟩

/-- Cash at 1 on each pure-power buyer from the physical contact and the finite rooted target. -/
theorem power {P : ℕ → Prop} (inv : Inv P) {t k : ℕ} (lo : 130 ≤ k)
    (folded : head t = 2^(15+k)) (below : Below old P (buyer t)) :
    (P (buyer t) ↔ P 1) ∧ (P (9*buyer t-1) ↔ P 1) := by
  have both := targets inv (w:=1) (by decide) lo (by simpa only [Nat.mul_one] using folded) below
  have root : shortcutStep^[485] (1+3^65) = 1 := by
    rw [←run_eq]; decide +kernel
  have upper : P (9*buyer t-1) ↔ P (1+3^65) := by simpa only [Nat.mul_one] using both.2
  exact ⟨both.1, upper.trans ((line inv 485 _).trans (Iff.of_eq (congrArg P root)))⟩

/-- A single original wallet anchors the whole deep binary residue class, at every positive cofactor. -/
theorem anchored {P : ℕ → Prop} (inv : Inv P) {t k w : ℕ} (wp : 0 < w) (lo : 755 ≤ k)
    (folded : head t = 2^(15+k)*w) (below : Below old P (buyer t)) :
    (P (buyer t) ↔ P 1) ∧ (P (9*buyer t-1) ↔ P 1) := by
  have both := targets inv wp (by omega) folded below
  have pool : Row314PositiveFloor.Pool P (old (buyer t)) := below
  have lower : 2^(15+755)*w ≤ head t := by
    rw [folded]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have size := section_size t
  have p := Row314SignBudget.price.2.2
  have oldB : old (buyer t) = L*buyer t := Row314UnitContacts.price29 t
  have cashLo : 3*2^669*(3*w+1) ≤ 7*buyer t := by omega
  have cashHi : 6*2^669*(1+3^65*w) ≤ 7*buyer t := by omega
  have low : P w ↔ P 1 := by
    apply Row314SignBudget.all_inputs inv pool wp
    rw [p, oldB]
    calc
      _ = L*(3*2^669*(3*w+1)) := by ring
      _ ≤ L*(7*buyer t) := Nat.mul_le_mul_left _ cashLo
      _ = _ := by ring
  have high : P (1+3^65*w) ↔ P 1 := by
    apply Row314SignBudget.interval inv pool (by omega) (by omega)
    rw [p, oldB]
    calc
      _ = L*(6*2^669*(1+3^65*w)) := by ring
      _ ≤ L*(7*buyer t) := Nat.mul_le_mul_left _ cashHi
      _ = _ := by ring
  exact ⟨both.1.trans low,both.2.trans high⟩

/-- Original Below pays the actual comparison on the whole 770-bit binary class. -/
theorem purchase {P : ℕ → Prop} (inv : Inv P) {t : ℕ} (cell : 2^770 ∣ head t)
    (below : Below old P (buyer t)) : ThreeLowPairRank.Q P (buyer t) := by
  obtain ⟨w,eq⟩ := cell
  have wp : 0 < w := by
    by_contra! z
    have h : w = 0 := by omega
    simp [head,h] at eq
  have both := anchored inv wp (show 755 ≤ 755 by decide) eq below
  exact both.1.trans both.2.symm

end CollatzConjecture.Ray29PositiveDyadicSection

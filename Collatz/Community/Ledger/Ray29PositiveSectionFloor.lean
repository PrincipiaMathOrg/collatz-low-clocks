import Collatz.Community.Ledger.Ray29PositiveDyadicSection
import Collatz.Community.Ledger.Row314LowerAnchor

namespace CollatzConjecture.Ray29PositiveSectionFloor
open Ray29TwoPortSection (buyer)
open Ray29PositiveDyadicSection (head even_heads targets)
open Row314CriticalOriginal (old L)
open Row314CriticalTransfer (Inv)
open Row314PositiveFloor (Pool line)
open Row314CommonRank (Below)

set_option maxRecDepth 60000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 4096

private theorem factor {t c w : ℕ} (folded : head t = c*w) : 0 < w ∧ w%3 ≠ 0 := by
  have residue : head t % 3 = 2 := by unfold head; omega
  have u : w%3 ≠ 0 := by
    intro bad
    have zero : (c*w)%3=0 := by rw [Nat.mul_mod,bad]; simp
    rw [folded,zero] at residue
    contradiction
  exact ⟨by omega,u⟩

private theorem size (t : ℕ) : 7*head t ≤ 2*buyer t := by unfold head buyer; omega

private theorem high {P : ℕ → Prop} (inv : Inv P) {R w : ℕ} (pool : Pool P R)
    (wp : 0 < w) (unit : w%3 ≠ 0) (reserve : L*(2^636*w) ≤ R) :
    P (1+3^65*w) ↔ P w := by
  apply (Row314LowerAnchor.high inv pool wp unit ?_).2
  have p : Row314CostedPointed.K*(2^666*w)=L*(2^636*w) := by
    unfold Row314CriticalOriginal.L
    ring
  exact p.le.trans reserve

/-- Price the two actual ray endpoints together with the unit w, at any independent original Pool. -/
theorem labels {P : ℕ → Prop} (inv : Inv P) {t j w R : ℕ}
    (folded : head t = 2^(15+2*j)*w) (lo : 65 ≤ j) (pool : Pool P R)
    (sweep : L*(3^j*w) ≤ R) (reserve : L*(2^636*w) ≤ R) :
    (P (buyer t) ↔ P w) ∧ (P (9*buyer t-1) ↔ P w) := by
  obtain ⟨wp,unit⟩ := factor folded
  have p := even_heads folded
  have a := (Row314PositiveFloor.descend inv pool wp lo sweep).1
  exact ⟨(line inv (39+2*j) _).trans (Iff.of_eq (congrArg P p.1)),
    (line inv (39+2*j) _).trans ((Iff.of_eq (congrArg P p.2)).trans
      (a.trans (high inv pool wp unit reserve)))⟩

/-- For j ≥ 422, the price L*3^j*w pays all three interfaces in the same pool. -/
theorem terminal_price {P : ℕ → Prop} (inv : Inv P) {t j w R : ℕ}
    (folded : head t = 2^(15+2*j)*w) (lo : 422 ≤ j) (pool : Pool P R)
    (sweep : L*(3^j*w) ≤ R) :
    (P (buyer t) ↔ P 1) ∧ (P (9*buyer t-1) ↔ P 1) := by
  obtain ⟨wp,unit⟩ := factor folded
  have g : 3^422 ≤ (3:ℕ)^j := Nat.pow_le_pow_right (by decide) lo
  have reserve := (Nat.mul_le_mul_left L (Nat.mul_le_mul_right w
    ((show (2:ℕ)^636 ≤ 3^422 by decide +kernel).trans g))).trans sweep
  have both := labels inv folded (by omega) pool sweep reserve
  have unitCap : 6*(Row314SignBudget.fee*w) ≤ 7*R := by
    have f : 6*(2:ℕ)^669 ≤ 7*3^j := (show 6*(2:ℕ)^669 ≤ 7*3^422 by decide +kernel).trans
      (Nat.mul_le_mul_left _ g)
    rw [Row314SignBudget.price.2.2]
    calc
      _ = L*((6*2^669)*w) := by ring
      _ ≤ L*((7*3^j)*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ f)
      _ = 7*(L*(3^j*w)) := by ring
      _ ≤ 7*R := Nat.mul_le_mul_left _ sweep
  have one := Row314SignBudget.interval inv pool wp unit unitCap
  exact ⟨both.1.trans one,both.2.trans one⟩

/-- On a pure-power section the paid positive phase already has a known finite orbit. -/
theorem pure {P : ℕ → Prop} (inv : Inv P) {t j R : ℕ}
    (folded : head t = 2^(15+2*j)) (lo : 65 ≤ j) (pool : Pool P R)
    (sweep : L*3^j ≤ R) :
    (P (buyer t) ↔ P 1) ∧ (P (9*buyer t-1) ↔ P 1) := by
  have p := even_heads (w:=1) (by simpa only [Nat.mul_one] using folded)
  have descended := (Row314PositiveFloor.descend inv pool (by decide : 0 < 1) lo
    (by simpa only [Nat.mul_one] using sweep)).1
  have e : shortcutStep^[485] (1+3^65) = 1 := by decide +kernel
  simp only [Nat.mul_one] at p descended
  exact ⟨(line inv (39+2*j) _).trans (Iff.of_eq (congrArg P p.1)),
    (line inv (39+2*j) _).trans ((Iff.of_eq (congrArg P p.2)).trans
      (descended.trans ((line inv 485 _).trans (Iff.of_eq (congrArg P e)))))⟩

/-- The original Below at depth 635 already equates both labels to the cofactor's label. -/
theorem original_labels {P : ℕ → Prop} (inv : Inv P) {t k w : ℕ}
    (folded : head t = 2^(15+k)*w) (lo : 620 ≤ k) (below : Below old P (buyer t)) :
    (P (buyer t) ↔ P w) ∧ (P (9*buyer t-1) ↔ P w) := by
  obtain ⟨wp,unit⟩ := factor folded
  have s := size t
  have g : 2^(15+620)*w ≤ head t := by
    rw [folded]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have oldB : old (buyer t) = L*buyer t := Row314UnitContacts.price29 t
  have reserve : L*(2^636*w) ≤ old (buyer t) := by
    rw [oldB]
    exact Nat.mul_le_mul_left _ (by omega)
  have both := targets inv wp (by omega) folded below
  exact ⟨both.1,both.2.trans (high inv below wp unit reserve)⟩

/-- Original Below anchors each arm at 1 on the whole 667-bit residue class. -/
theorem original_anchored {P : ℕ → Prop} (inv : Inv P) {t : ℕ} (cell : 2^667 ∣ head t)
    (below : Below old P (buyer t)) :
    (P (buyer t) ↔ P 1) ∧ (P (9*buyer t-1) ↔ P 1) := by
  obtain ⟨w,folded⟩ := cell
  obtain ⟨wp,unit⟩ := factor folded
  have both := original_labels inv (k:=652) folded (by decide) below
  have s := size t
  rw [folded] at s
  have cash : 6*2^669*w ≤ 7*buyer t := by omega
  have cap : 6*(Row314SignBudget.fee*w) ≤ 7*old (buyer t) := by
    rw [Row314SignBudget.price.2.2, show old (buyer t) = L*buyer t from Row314UnitContacts.price29 t]
    calc
      _ = L*(6*2^669*w) := by ring
      _ ≤ L*(7*buyer t) := Nat.mul_le_mul_left _ cash
      _ = _ := by ring
  have one := Row314SignBudget.interval inv below wp unit cap
  exact ⟨both.1.trans one,both.2.trans one⟩

private theorem three_odd {P : ℕ → Prop} (inv : Inv P) (u : ℕ) :
    P (7+24*u) ↔ P (26+81*u) := by
  have p1 : shortcutStep (7+24*u)=11+36*u := by
    simp only [shortcutStep,Nat.even_iff]; split <;> omega
  have p2 : shortcutStep (11+36*u)=17+54*u := by
    simp only [shortcutStep,Nat.even_iff]; split <;> omega
  have p3 : shortcutStep (17+54*u)=26+81*u := by
    simp only [shortcutStep,Nat.even_iff]; split <;> omega
  exact (inv _).trans ((Iff.of_eq (congrArg P p1)).trans ((inv _).trans
    ((Iff.of_eq (congrArg P p2)).trans ((inv _).trans (Iff.of_eq (congrArg P p3))))))

private theorem residue_price {b u : ℕ} (s : 7*(2^666*(26+81*u)) ≤ 2*b) :
    6*2^669*(7+24*u) ≤ 7*b := by omega

private theorem decompose {w : ℕ} (addr : w%81=26) : w=26+81*(w/81) := by omega

private theorem predecessor_unit (u : ℕ) : (7+24*u)%3 ≠ 0 := by omega

/-- The authentic cofactor is 26 modulo 81. Its explicit three-odd predecessor halves the cost again. -/
theorem original_anchored666 {P : ℕ → Prop} (inv : Inv P) {t : ℕ} (cell : 2^666 ∣ head t)
    (below : Below old P (buyer t)) :
    (P (buyer t) ↔ P 1) ∧ (P (9*buyer t-1) ↔ P 1) := by
  obtain ⟨w,folded⟩ := cell
  have both := original_labels inv (k:=651) folded (by decide) below
  have h : w%81=26 := by
    have address : 55*head t %81=26 := by
      unfold head
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_mod, Nat.mul_mod (55*847288609443)]
      simp only [show (55*847288609443:ℕ)%81=0 by decide, Nat.zero_mul,
        Nat.add_zero, Nat.mod_mod]
    rw [folded, ← Nat.mul_assoc, Nat.mul_mod (55*2^666)] at address
    simpa only [show (55*2^666:ℕ)%81=1 by decide +kernel, Nat.one_mul, Nat.mod_mod] using address
  let u := w/81
  have wrep : w=26+81*u := decompose h
  have connect : P (7+24*u) ↔ P w :=
    (three_odd inv u).trans (Iff.of_eq (congrArg P wrep.symm))
  have s := size t
  rw [folded,wrep] at s
  have cash := residue_price s
  have cap : 6*(Row314SignBudget.fee*(7+24*u)) ≤ 7*old (buyer t) := by
    rw [Row314SignBudget.price.2.2, show old (buyer t) = L*buyer t from Row314UnitContacts.price29 t]
    calc
      _ = L*(6*2^669*(7+24*u)) := by ring
      _ ≤ L*(7*buyer t) := Nat.mul_le_mul_left _ cash
      _ = _ := by ring
  have one := Row314SignBudget.interval inv below (Nat.add_pos_left (by decide : 0 < 7) _)
    (predecessor_unit u) cap
  exact ⟨both.1.trans (connect.symm.trans one),both.2.trans (connect.symm.trans one)⟩

end CollatzConjecture.Ray29PositiveSectionFloor

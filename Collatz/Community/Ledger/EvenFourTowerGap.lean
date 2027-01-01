import Collatz.Community.Ledger.SameCofactorTowerGap
import Mathlib
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-way tower gaps of four and nonfree gaps of three

At the input `v = 2^28*u - 19`, one binary gap-four comparison and
two ordinary traces compare the binary heights 22 and 15 of `u`.
Repeating gap-four returns to heights 2 and 3, so the gap-four
hypothesis supplies the established append-one criterion.
-/
namespace CollatzConjecture.EvenFourTowerGap

open Function
open SameCofactorTowerGap (Gap AllGap)
open private F swapFactors from Collatz.Community.Ledger.DeepTowerJumpTwo
open private free from Collatz.Community.Ledger.SameCofactorTowerGap

/-- Appending four binary ones in both directions from every height-two input. -/
def BinaryFour (P : ℕ → Prop) : Prop :=
  ∀ u : ℕ, 0<u → (P (4*u-1) ↔ P (64*u-1))

/-- Only residue-one crests are queried in this gap-three condition. -/
def NonfreeThree (P : ℕ → Prop) : Prop :=
  ∀ g w : ℕ, 2≤g → Odd w → w%3≠0 → (3^g*w)%4=1 → Gap P g 3 w

private def start (u : ℕ) : ℕ := 2^28*u-19

/-- Two ordinary endpoint identities on the entire positive input progression. -/
theorem traces {u : ℕ} (pos : 0<u) :
    shortcutStep^[34] (64*start u-1)=3^15*u-1 ∧
    shortcutStep^[11] (4*start u-1)=2^19*3^3*u-1 := by
  obtain ⟨t,rfl⟩ : ∃ t, u=t+1 := ⟨u-1,by omega⟩
  constructor
  · rw [show 64*start (t+1)-1=17179867967+2^34*t by unfold start; omega,
      shortcutIterate_add_pow, show shortcutStep^[34] 17179867967=14348906 by decide,
      show shortcutSlope 34 17179867967=14348907 by decide]
    omega
  · rw [show 4*start (t+1)-1=1073741747+2^11*(2^19*t) by unfold start; omega,
      shortcutIterate_add_pow, show shortcutStep^[11] 1073741747=14155775 by decide,
      show shortcutSlope 11 1073741747=27 by decide]
    omega

private theorem binary_repeat {P : ℕ→Prop} (h : BinaryFour P) {u : ℕ}
    (pos : 0<u) (k : ℕ) : P (4*u-1) ↔ P (2^(4*k+2)*u-1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have lower : 4*(2^(4*k)*u)=2^(4*k+2)*u := by rw [pow_add]; ring
    have upper : 64*(2^(4*k)*u)=2^(4*(k+1)+2)*u := by
      rw [show 4*(k+1)+2=4*k+6 by omega,pow_add]
      ring
    have j := h (2^(4*k)*u) (by positivity)
    rw [lower,upper] at j
    exact ih.trans j

/-- The two-way gap-four condition gives the two-way append-one comparison
for any shortcut-invariant label. -/
theorem append_one_of_binary_four {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h : BinaryFour P) (u : ℕ) (pos : 0<u) : P (4*u-1) ↔ P (8*u-1) := by
  obtain ⟨upper,lower⟩ := traces pos
  have up := OneFamilyChainEndToEnd.label_iterate inv 34 (64*start u-1)
  have lo := OneFamilyChainEndToEnd.label_iterate inv 11 (4*start u-1)
  rw [upper] at up
  rw [lower] at lo
  have switchHi : P (3^15*u-1) ↔ P (2^15*u-1) := (swapFactors inv 15 u pos).symm
  have shift : 2^3*(2^19*u)=2^22*u := by ring
  have shift' : 3^3*(2^19*u)=2^19*3^3*u := by ring
  have switchLo := swapFactors inv 3 (2^19*u) (by positivity)
  rw [shift,shift'] at switchLo
  have vpos : 0<start u := by unfold start; omega
  have cross : P (2^22*u-1) ↔ P (2^15*u-1) :=
    switchLo.trans (lo.symm.trans ((h _ vpos).trans (up.trans switchHi)))
  have low := binary_repeat h pos 5
  have high := binary_repeat h (u:=2*u) (by positivity) 3
  rw [show 4*(2*u)=8*u by ring] at high
  change P (8*u-1) ↔ P (2^14*(2*u)-1) at high
  rw [show 2^14*(2*u)=2^15*u by ring] at high
  exact low.trans (cross.trans high.symm)

/-- A gap of four decomposes into one nonfree gap of three and one free
ordinary edge, whichever crest phase is present. -/
theorem all_gap_four_of_nonfree_three {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h : NonfreeThree P) : AllGap P 4 := by
  intro g w hg odd unit
  have ow : (3^g*w)%2=1 := Nat.odd_iff.mp ((Odd.pow (by decide : Odd 3)).mul odd)
  by_cases phase : (3^g*w)%4=1
  · have top : 3^(g+3)*w=27*(3^g*w) := by rw [pow_add];ring
    have step := free inv (g:=g+3) (w:=w) (by rw [top];omega)
    exact (h g w hg odd unit phase).trans step
  · have far : (3^g*w)%4=3 := by omega
    have next : 3^(g+1)*w=3*(3^g*w) := by rw [pow_succ];ring
    have gate := h (g+1) w (by omega) odd unit (by rw [next];omega)
    exact (free inv far).trans gate

/-- On a nonfree crest, removing the last free edge recovers the gap of three. -/
theorem nonfree_three_of_all_gap_four {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h : AllGap P 4) : NonfreeThree P := by
  intro g w hg odd unit phase
  have top : 3^(g+3)*w=27*(3^g*w) := by rw [pow_add];ring
  have step := free inv (g:=g+3) (w:=w) (by rw [top];omega)
  exact (h g w hg odd unit).trans step.symm

/-- Exchange powers of two for powers of three, and then remove all
ternary factors of the remaining odd cofactor. -/
theorem binary_four_of_all_gap_four {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h : AllGap P 4) : BinaryFour P := by
  intro u pos
  obtain ⟨s,w,odd,form⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  have wp : 0<w := by obtain ⟨r,e⟩ := odd;omega
  obtain ⟨j,v,unit,split⟩ := Nat.exists_eq_pow_mul_and_not_dvd wp.ne' 3 (by decide)
  have ov : Odd v := by
    apply Nat.odd_iff.mpr
    by_contra! no
    have even : v%2=0 := by omega
    have contradiction : w%2=0 := by rw [split,Nat.mul_mod,even];simp
    have odd' := Nat.odd_iff.mp odd
    omega
  have lo := swapFactors inv (s+2) w wp
  have hi := swapFactors inv (s+6) w wp
  have eqL : 4*u=2^(s+2)*w := by rw [form,pow_add];ring
  have eqH : 64*u=2^(s+6)*w := by rw [form,pow_add];ring
  rw [←eqL] at lo
  rw [←eqH] at hi
  rw [show 3^(s+2)*w=3^(s+2+j)*v by rw [split,pow_add];ring] at lo
  rw [show 3^(s+6)*w=3^((s+2+j)+4)*v by
    rw [split,show s+2+j+4=s+6+j by omega,pow_add];ring] at hi
  exact lo.trans ((h (s+2+j) v (by omega) ov
    (fun z => unit (Nat.dvd_of_mod_eq_zero z))).trans hi.symm)

/-- The converse transport works for every odd ternary unit at every allowed grade. -/
theorem all_gap_four_of_binary_four {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h : BinaryFour P) : AllGap P 4 := by
  intro g w hg odd _
  obtain ⟨s,rfl⟩ : ∃ s, g=s+2 := ⟨g-2,by omega⟩
  have wp : 0<w := by obtain ⟨r,e⟩ := odd;omega
  have lo := swapFactors inv (s+2) w wp
  have hi := swapFactors inv (s+6) w wp
  have gate := h (2^s*w) (by positivity)
  rw [show 4*(2^s*w)=2^(s+2)*w by rw [pow_add];ring,
    show 64*(2^s*w)=2^(s+6)*w by rw [pow_add];ring] at gate
  exact lo.symm.trans (gate.trans hi)

theorem collatz_iff_binary_four : (∀ n, 0<n → ReachesOne n) ↔ BinaryFour ReachesOne := by
  constructor
  · intro all u pos
    exact iff_of_true (all _ (by omega)) (all _ (by omega))
  · intro h
    exact DeepTowerJumpTwo.collatz_iff_append_one.mpr
      (fun u pos => (append_one_of_binary_four
        OneFamilyChainEndToEnd.reachesOne_shortcut_invariant h u pos).mp)

theorem collatz_iff_gap_four :
    (∀ n, 0<n → ReachesOne n) ↔ AllGap ReachesOne 4 :=
  collatz_iff_binary_four.trans
    ⟨all_gap_four_of_binary_four OneFamilyChainEndToEnd.reachesOne_shortcut_invariant,
     binary_four_of_all_gap_four OneFamilyChainEndToEnd.reachesOne_shortcut_invariant⟩

theorem collatz_iff_nonfree_three :
    (∀ n, 0<n → ReachesOne n) ↔ NonfreeThree ReachesOne :=
  collatz_iff_gap_four.trans
    ⟨nonfree_three_of_all_gap_four OneFamilyChainEndToEnd.reachesOne_shortcut_invariant,
     all_gap_four_of_nonfree_three OneFamilyChainEndToEnd.reachesOne_shortcut_invariant⟩

#print axioms traces
#print axioms append_one_of_binary_four
#print axioms collatz_iff_binary_four
#print axioms collatz_iff_gap_four
#print axioms collatz_iff_nonfree_three
end CollatzConjecture.EvenFourTowerGap

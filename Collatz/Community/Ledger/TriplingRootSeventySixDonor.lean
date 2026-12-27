import Collatz.Community.Ledger.TriplingChargedClassRank

/-! # Alternative root 76: donor reduction and the fixed-selector subray

Formalizes n-92622e3bb8 (@williamblount) at the alternative rank `A = M10 ++ [(576,460)]`
(n-586d00fd22), for part lean-150ad3ea06c5.

`M10` is written out literally: the ten marks of `TriplingClockTwoNine.marks` with `(288,136)`
replaced by `(576,136)`, so that 424 mod 576 stays uncharged.  `A` charges exactly the residues
mod 576 of the normalized mask `retained-mask.txt` of the note's archive.

* `donor_reduction`: the literal donor tree of original root `(3519, 248832)` (donor-m9.json)
  with its one failing terminal `(501183, 995328)` replaced by any `t`: if `t` passes `gSafe` there,
  the amended tree passes at the original root.  The other 11 terminals are kernel-checked.
* `bad_terminal`: the old terminal word fails at `A` (its gate 14255884 + 28311552 j is 460 mod 576).
* `selector_descent`: on the input `1496511 + 3981312 t` (original k = 6 + 16 t) the prefix
  `ODGOHHOHOHHH` with one paid helper reaches `2130775 + 5668704 t`, and the fixed tower selector
  takes the lower arm `1065387 + 2834352 t`, strictly smaller, under the same `Below` and price
  hypotheses as `gSafe_sound`.  This is a one-arm semantic descent, not an `NCover` leaf. -/

namespace CollatzConjecture.TriplingRootSeventySixDonor
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingLowClockTree (NCover)
open private follow small walk_label small_sound from Collatz.Community.Ledger.TriplingTowerForkRoute

set_option maxRecDepth 100000

def M10 : List (ℕ × ℕ) :=
  [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),(576,136),(576,172),(576,280)]

def A : List (ℕ × ℕ) := M10 ++ [(576,460)]

/-- `A` charges 460 and not 424 mod 576. -/
theorem charges : (A.any fun c => 460 % c.1 == c.2) = true ∧ (A.any fun c => 424 % c.1 == c.2) = false := by
  decide

def keptLeft : NCover :=
  (.two (.word [2,0,4,2,1,1,2,1,2,1,1,1,2,2,1,1]) (.two (.two (.two (.word [2,2,2,2,2,2,1,2,2,2,2,1,2,1,1,1,0,0,0,3,0,3,3,3,3,0,3,3,3,0,0,0,4,2,2,2,1,1,2,1,2,1,1,1,1,1,1,1,1]) (.word [2,0,4,2,1,1,2,1,2,1,1,1,2,2,1,2,1,2,1])) (.word [2,0,4,2,1,1,2,1,2,1,1,1,2,2,1,2,1,1])) (.word [2,0,4,2,1,1,2,1,2,1,1,1,2,0,0,3,0,0,3,3,0,3,3,0,3,0,4,2,1,2,1,2,1,2,2,1,1,1,2,2,2,1,2,0,0,3,3,5,1,1,2,1,1,3])))
def keptRight : NCover :=
  (.two (.two (.two (.word [2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,0,0,3,0,4,2,1,2,2,2,1,1,1,2,2,1,2,0,0,3,5,1,2,2,1,2,1,1,1,1,3]) (.two (.two (.word [2,0,4,2,1,1,2,1,2,1,1,1,2,1,2,2,1,2,1]) (.fork [2,0,4,2,1,1,2,1,2,1,1,1,2,1] [] [2,2,5])) (.word [2,0,4,2,1,1,2,1,2,1,1,1,2,1,2,2,1,1]))) (.word [2,0,4,2,1,1,2,1,2,1,1,1,2,1,2,1])) (.word [2,0,4,2,1,1,2,1,2,1,1,1,2,1,1]))
def badLeaf : NCover := (.word [2,2,2,2,2,2,1,2,2,2,2,2,3,3,3,3,0,0,3,3,3,3,3,3,3,0,0,0,3,3,0,0,4,2,2,1,2,1,2,2,1,1,1,2,1,1,2,1,2,1,1,1,1,3,3])


/-- The literal donor tree of original root `(3519, 248832)`. -/
def donor : NCover := .two (.two keptLeft badLeaf) keptRight

/-- The donor with its failing terminal replaced. -/
def amended (t : NCover) : NCover := .two (.two keptLeft t) keptRight

theorem bad_terminal : gSafe A 38 38 badLeaf 501183 995328 = false := by decide +kernel

theorem kept_left : gSafe A 38 38 keptLeft 3519 995328 = true := by decide +kernel

theorem kept_right : gSafe A 38 38 keptRight 252351 497664 = true := by decide +kernel

/-- Eleven of the twelve terminals reprice at `A`; the twelfth is replaced by `t`. -/
theorem donor_reduction (t : NCover) (h : gSafe A 38 38 t 501183 995328 = true) :
    gSafe A 38 38 (amended t) 3519 248832 = true := by
  simp only [amended, gSafe, Bool.and_eq_true]
  exact ⟨⟨kept_left, h⟩, kept_right⟩

/-! ## The fixed-selector subray -/

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {V : ℕ → ℕ} (price : Prices A V) {B Ab Sb k : ℕ}
    (budget : Ab+Sb*k ≤ V B) (below : TriplingAgreementBelowWith V P B)
    {x y : Form} {w : List ℕ} (h : follow (pay A Ab Sb) x w=some y) :
    P (value x k) ↔ P (value y k) := by
  apply walk_label hp _ w x y h
  intro c hc hm paid
  obtain ⟨ok,sz⟩ := Bool.and_eq_true_iff.mp paid
  have strict : 1*value c k < Ab+Sb*k := small_sound sz k
  rw [one_mul] at strict
  exact below _ hc hm ((price c k ok).trans_lt (strict.trans_le budget))

/-- The single paid helper of the prefix is admissible and affordable at the input's budget. -/
theorem helper_paid : (4489534 % 9 = 1 ∧ 11943936 % 9 = 0) ∧
    pay A (38*1496511) (38*3981312) (4489534, 11943936) = true := by
  decide +kernel

/-- `ODGOHHOHOHHH` on `1496511 + 3981312 t`. -/
theorem prefix_walk : follow (pay A (38*1496511) (38*3981312)) (1496511, 3981312)
    [2,0,4,2,1,1,2,1,2,1,1,1] = some (2130775, 5668704) := by
  decide +kernel

private theorem step_odd {n : ℕ} (h : n%2=1) : shortcutStep n = (3*n+1)/2 := by
  have : ¬Even n := by rw [Nat.even_iff]; omega
  simp [shortcutStep, this]

private theorem step_even {n : ℕ} (h : n%2=0) : shortcutStep n = n/2 := by
  have : Even n := by rw [Nat.even_iff]; omega
  simp [shortcutStep, this]

/-- The tower selector at `x + 1 = 8 m` with `m ≡ 3 (mod 4)`: both `8m-1` and `4m-1` reach
`(27m-1)/4`. -/
theorem selector {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {m : ℕ} (hm : m%4=3) :
    P (8*m-1) ↔ P (4*m-1) := by
  have a1 : shortcutStep (8*m-1) = 12*m-1 := by rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (12*m-1) = 18*m-1 := by rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (18*m-1) = 27*m-1 := by rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (27*m-1) = (27*m-1)/2 := step_even (by omega)
  have a5 : shortcutStep ((27*m-1)/2) = (27*m-1)/4 := by rw [step_even (by omega)]; omega
  have b1 : shortcutStep (4*m-1) = 6*m-1 := by rw [step_odd (by omega)]; omega
  have b2 : shortcutStep (6*m-1) = 9*m-1 := by rw [step_odd (by omega)]; omega
  have b3 : shortcutStep (9*m-1) = (9*m-1)/2 := step_even (by omega)
  have b4 : shortcutStep ((9*m-1)/2) = (27*m-1)/4 := by rw [step_odd (by omega)]; omega
  have l : P (8*m-1) ↔ P ((27*m-1)/4) := by
    rw [hp (8*m-1), a1, hp (12*m-1), a2, hp (18*m-1), a3, hp (27*m-1), a4, hp ((27*m-1)/2), a5]
  have r : P (4*m-1) ↔ P ((27*m-1)/4) := by
    rw [hp (4*m-1), b1, hp (6*m-1), b2, hp (9*m-1), b3, hp ((9*m-1)/2), b4]
  exact l.trans r.symm

/-- Semantic original-wallet descent on the subray `1496511 + 3981312 t` through the fixed
selector's lower arm, under the hypotheses of `gSafe_sound` at `F = den = 38`. -/
theorem selector_descent {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {V : ℕ → ℕ} (price : Prices A V) {B t : ℕ}
    (below : TriplingAgreementBelowWith V P B) (budget : 38*(1496511+3981312*t) ≤ V B) :
    0 < 1065387+2834352*t ∧ 1065387+2834352*t < 1496511+3981312*t ∧
      (P (1496511+3981312*t) ↔ P (1065387+2834352*t)) := by
  have bud : 38*1496511+38*3981312*t ≤ V B := by linarith
  have w : P (1496511+3981312*t) ↔ P (2130775+5668704*t) :=
    label hp price (k:=t) bud below prefix_walk
  have s := selector hp (m:=266347+708588*t) (by omega)
  rw [show 8*(266347+708588*t)-1 = 2130775+5668704*t by omega,
    show 4*(266347+708588*t)-1 = 1065387+2834352*t by omega] at s
  exact ⟨by omega, by omega, w.trans s⟩

#print axioms donor_reduction
#print axioms bad_terminal
#print axioms selector_descent

end CollatzConjecture.TriplingRootSeventySixDonor

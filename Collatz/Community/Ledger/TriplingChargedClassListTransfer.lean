import Collatz.Community.Ledger.TriplingIntervalGermConclusion

/-! # Transfer of the cover test between charged class lists

`TriplingChargedClassRank.gSafe bl 38 38 t a s` buys gates only at affine forms that avoid every
class of `bl`, so it is monotone in `bl`: making the list *coarser* (replacing a class by one
that contains it, or dropping classes) can only keep accepted trees accepted.

* `Coarsens bl' bl`: every class of `bl` is contained in some class of `bl'`.
* `gSafe_of_coarsens`: `gSafe bl' F den t a s = true → gSafe bl F den t a s = true`.

The concrete instance is the clock-two decider.  Two ranks are in play:

* `(16,10) :: TriplingClockThreeSixEight.banned`, the 28-class list of the decider
  (26 classes of `TriplingClockThreeTree.banned`, the profile class `4672 mod 9216` of `(3;6,8)`,
  and the whole clock-two class `10 mod 16`);
* `jointAmended`, the 37-class merged list, equal by `rfl` to
  `(16,10) :: TriplingClockThreeJointFourthTree.banned` (that module is not imported here, to keep
  this file's import closure small; its `banned` is
  `TriplingClockThreeTree.banned ++ TriplingClockThreeSixteenClassification.deepThree ++
  [(4608,3520),(4608,2368),(2304,1504),(2304,928)]`).

The two lists are not nested: `4672 mod 9216` is in the first and not in the second, and the ten
deep clock-three and clock-two classes are in the second and not in the first.  They are ordered
by `Coarsens`, because `4672 mod 9216` is contained in `576 mod 1024`
(`six_eight_class_absorbed`).  So `gSafe_joint_to_six_eight` holds and the reverse does not:
an obstruction for every `NCover` at the 28-class decider rank implies one at the merged rank
(`kill_six_eight_to_joint`), while an obstruction at the merged rank says nothing about the
decider.  `kill_joint_of_nofork` is the fork-free obstruction of
`TriplingIntervalGermTree.kill_six_eight` carried to the merged rank. -/

namespace CollatzConjecture.TriplingChargedClassListTransfer
open TriplingAffineRoute TriplingChargedClassRank
open TriplingLowClockTree (NCover)
open TriplingIntervalChargedExcept (avoids)
open private stepForm follow finish small from Collatz.Community.Ledger.TriplingTowerForkRoute

set_option maxRecDepth 10000

/-! Shared submission body: transfer of the cover test between charged class lists.
Uses only `rfl`-proved local unfolding lemmas, so no equation lemmas of the project's own
definitions are generated. -/

private theorem avoids_eq (x : Form) (m r : ℕ) :
    avoids x m r = decide (x.1 % x.2.gcd m ≠ r % x.2.gcd m) := rfl

private theorem permit_eq (bl : List (ℕ × ℕ)) (x : Form) :
    permit bl x = bl.all (fun c => avoids x c.1 c.2) := rfl

private theorem pay_eq (bl : List (ℕ × ℕ)) (A S : ℕ) (x : Form) :
    pay bl A S x = (permit bl x && small A S 1 x) := rfl

private theorem finish_none (Ab Sb den : ℕ) : finish Ab Sb den none = false := rfl

private theorem follow_nil (f : Form → Bool) (x : Form) : follow f x [] = some x := rfl

private theorem follow_cons (f : Form → Bool) (x : Form) (op : ℕ) (w : List ℕ) :
    follow f x (op :: w) = (stepForm f x op).bind (fun y => follow f y w) := rfl

private theorem stepForm_zero (f : Form → Bool) (x : Form) :
    stepForm f x 0 = some (2*x.1, 2*x.2) := rfl

private theorem stepForm_one (f : Form → Bool) (x : Form) :
    stepForm f x 1 = if x.1%2=0 ∧ x.2%2=0 then some (x.1/2, x.2/2) else none := rfl

private theorem stepForm_two (f : Form → Bool) (x : Form) :
    stepForm f x 2 = if x.1%2=1 ∧ x.2%2=0 then some ((3*x.1+1)/2, 3*x.2/2) else none := rfl

private theorem stepForm_three (f : Form → Bool) (x : Form) :
    stepForm f x 3 = if x.1%3=2 ∧ x.2%3=0 then some ((2*x.1-1)/3, 2*x.2/3) else none := rfl

private theorem stepForm_four (f : Form → Bool) (x : Form) :
    stepForm f x 4 =
      if x.1%9=1 ∧ x.2%9=0 ∧ f x=true then some (9*x.1-1, 9*x.2) else none := rfl

private theorem stepForm_five (f : Form → Bool) (x : Form) :
    stepForm f x 5 =
      if x.1%81=8 ∧ x.2%81=0 ∧ f ((x.1+1)/9,x.2/9)=true then some ((x.1+1)/9,x.2/9) else none :=
  rfl

private theorem stepForm_big (f : Form → Bool) (x : Form) (k : ℕ) :
    stepForm f x (k+6) = none := rfl

private theorem gPlain_eq (bl : List (ℕ × ℕ)) (a s F den : ℕ) (w : List ℕ) :
    gPlain bl a s F den w = finish (F*a) (F*s) den (follow (pay bl (F*a) (F*s)) (a,s) w) := rfl

private theorem gFork_eq (bl : List (ℕ × ℕ)) (a s F den : ℕ) (p l r : List ℕ) :
    gFork bl a s F den p l r =
      (match follow (pay bl (F*a) (F*s)) (a,s) p with
       | none => false
       | some x => decide (x.1%2=1 ∧ x.2%2=0) &&
           finish (F*a) (F*s) den (follow (pay bl (F*a) (F*s)) ((x.1-1)/2,x.2/2) l) &&
           finish (F*a) (F*s) den (follow (pay bl (F*a) (F*s)) (2*x.1+1,2*x.2) r)) := rfl

private theorem gSafe_two_eq (bl : List (ℕ × ℕ)) (F den : ℕ) (l r : NCover) (a s : ℕ) :
    gSafe bl F den (.two l r) a s =
      (gSafe bl F den l a (2*s) && gSafe bl F den r (a+s) (2*s)) := rfl

private theorem gSafe_three_eq (bl : List (ℕ × ℕ)) (F den : ℕ) (l m r : NCover) (a s : ℕ) :
    gSafe bl F den (.three l m r) a s =
      (gSafe bl F den l a (3*s) && gSafe bl F den m (a+s) (3*s) &&
        gSafe bl F den r (a+2*s) (3*s)) := rfl

/-- A coarser class absorbs a finer one: if every integer in the class `r` modulo `m` lies in
the class `r'` modulo `m'`, then an affine form missing the coarse class misses the fine one. -/
theorem avoids_of_dvd {x : Form} {m r m' r' : ℕ} (hd : m' ∣ m) (hr : r % m' = r')
    (h : avoids x m' r' = true) : avoids x m r = true := by
  rw [avoids_eq] at h ⊢
  simp only [decide_eq_true_eq, ne_eq] at h ⊢
  intro hit
  have hg : x.2.gcd m' ∣ x.2.gcd m :=
    Nat.dvd_gcd (Nat.gcd_dvd_left x.2 m') ((Nat.gcd_dvd_right x.2 m').trans hd)
  have e : Nat.ModEq (x.2.gcd m') x.1 r := Nat.ModEq.of_dvd hg hit
  apply h
  rw [← hr, Nat.mod_mod_of_dvd r (Nat.gcd_dvd_right x.2 m')]
  exact e

/-- Every class of `bl` is absorbed by some class of `bl'`. -/
def Coarsens (bl' bl : List (ℕ × ℕ)) : Prop :=
  ∀ c ∈ bl, ∃ d ∈ bl', d.1 ∣ c.1 ∧ c.2 % d.1 = d.2

instance (bl' bl : List (ℕ × ℕ)) : Decidable (Coarsens bl' bl) := by
  unfold Coarsens; infer_instance

theorem permit_of_coarsens {bl bl' : List (ℕ × ℕ)} (sub : Coarsens bl' bl) (x : Form)
    (h : permit bl' x = true) : permit bl x = true := by
  rw [permit_eq, List.all_eq_true] at h ⊢
  intro c hc
  obtain ⟨d, hd, hdvd, hres⟩ := sub c hc
  exact avoids_of_dvd hdvd hres (h d hd)

theorem pay_of_coarsens {bl bl' : List (ℕ × ℕ)} (sub : Coarsens bl' bl) (A S : ℕ) (x : Form)
    (h : pay bl' A S x = true) : pay bl A S x = true := by
  rw [pay_eq] at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨permit_of_coarsens sub x h.1, h.2⟩

private theorem stepForm_mono {f g : Form → Bool} (hfg : ∀ x, f x = true → g x = true)
    {x y : Form} {op : ℕ} (h : stepForm f x op = some y) : stepForm g x op = some y := by
  rcases op with _|_|_|_|_|_|op
  · rw [stepForm_zero] at h ⊢; exact h
  · rw [stepForm_one] at h ⊢; exact h
  · rw [stepForm_two] at h ⊢; exact h
  · rw [stepForm_three] at h ⊢; exact h
  · rw [stepForm_four] at h ⊢
    split at h
    · rename_i hc
      rw [if_pos ⟨hc.1, hc.2.1, hfg x hc.2.2⟩]
      exact h
    · exact absurd h (by simp)
  · rw [stepForm_five] at h ⊢
    split at h
    · rename_i hc
      rw [if_pos ⟨hc.1, hc.2.1, hfg _ hc.2.2⟩]
      exact h
    · exact absurd h (by simp)
  · rw [stepForm_big] at h
    exact absurd h (by simp)

private theorem follow_mono {f g : Form → Bool} (hfg : ∀ x, f x = true → g x = true)
    (w : List ℕ) {x y : Form} (h : follow f x w = some y) : follow g x w = some y := by
  induction w generalizing x with
  | nil => rw [follow_nil] at h ⊢; exact h
  | cons op rest ih =>
    cases hs : stepForm f x op with
    | none => rw [follow_cons, hs] at h; exact absurd h (by simp)
    | some z =>
      rw [follow_cons, hs, Option.bind_some] at h
      rw [follow_cons, stepForm_mono hfg hs, Option.bind_some]
      exact ih h

private theorem finish_some {Ab Sb den : ℕ} {o : Option Form} (h : finish Ab Sb den o = true) :
    ∃ x, o = some x ∧ finish Ab Sb den (some x) = true := by
  cases o with
  | none => rw [finish_none] at h; exact absurd h (by simp)
  | some x => exact ⟨x, rfl, h⟩

theorem gPlain_of_coarsens {bl bl' : List (ℕ × ℕ)} (sub : Coarsens bl' bl) {a s F den : ℕ}
    (w : List ℕ) (h : gPlain bl' a s F den w = true) : gPlain bl a s F den w = true := by
  rw [gPlain_eq] at h ⊢
  obtain ⟨x, hx, hfin⟩ := finish_some h
  rw [follow_mono (pay_of_coarsens sub (F*a) (F*s)) w hx]
  exact hfin

theorem gFork_of_coarsens {bl bl' : List (ℕ × ℕ)} (sub : Coarsens bl' bl) {a s F den : ℕ}
    (p l r : List ℕ) (h : gFork bl' a s F den p l r = true) :
    gFork bl a s F den p l r = true := by
  have mono := pay_of_coarsens sub (F*a) (F*s)
  rw [gFork_eq] at h ⊢
  cases hp : follow (pay bl' (F*a) (F*s)) (a,s) p with
  | none => rw [hp] at h; exact absurd h (by simp)
  | some x =>
    rw [hp] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hodd, hl⟩, hr⟩ := h
    rw [follow_mono mono p hp]
    obtain ⟨u, hu, hfu⟩ := finish_some hl
    obtain ⟨v, hv, hfv⟩ := finish_some hr
    simp only [Bool.and_eq_true]
    exact ⟨⟨hodd, by rw [follow_mono mono l hu]; exact hfu⟩,
      by rw [follow_mono mono r hv]; exact hfv⟩

/-- The cover test is monotone in the charged class list: relaxing the list to a coarser one
keeps every accepted tree accepted, words and tower forks alike.  Contrapositive: an obstruction
proved for the finer list `bl` transfers to every list `bl'` that coarsens it. -/
theorem gSafe_of_coarsens {bl bl' : List (ℕ × ℕ)} (sub : Coarsens bl' bl) {F den : ℕ}
    (t : NCover) (a s : ℕ) (h : gSafe bl' F den t a s = true) : gSafe bl F den t a s = true := by
  induction t generalizing a s with
  | word w => exact gPlain_of_coarsens sub w h
  | fork p l r => exact gFork_of_coarsens sub p l r h
  | two l r hl hr =>
    rw [gSafe_two_eq] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨hl _ _ h.1, hr _ _ h.2⟩
  | three l m r hl hm hr =>
    rw [gSafe_three_eq] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨hl _ _ h.1.1, hm _ _ h.1.2⟩, hr _ _ h.2⟩

/-! The two concrete ranks of the clock-two decider. -/

/-- The 37-class merged rank with the clock-two class prepended: this is
`(16,10) :: TriplingClockThreeJointFourthTree.banned` written out. -/
def jointAmended : List (ℕ × ℕ) :=
  (16,10) :: (TriplingClockThreeTree.banned ++
    [(1024,576),(512,352),(512,288),(256,16),(256,176),(128,8)] ++
    [(4608,3520),(4608,2368),(2304,1504),(2304,928)])

/-- `4672 mod 9216`, the admitted parents of the profile `(3;6,8)`, is contained in
`576 mod 1024`, one of the six deep clock-three classes of the merged rank. -/
theorem six_eight_class_absorbed : (1024 ∣ 9216) ∧ 4672 % 1024 = 576 := by decide

theorem joint_coarsens_six_eight :
    Coarsens jointAmended ((16,10) :: TriplingClockThreeSixEight.banned) := by decide +kernel

/-- Every tree accepted at the merged 37-class rank is accepted at the 28-class decider rank:
the decider is the harder of the two tests. -/
theorem gSafe_joint_to_six_eight (t : NCover) (a s : ℕ)
    (h : gSafe jointAmended 38 38 t a s = true) :
    gSafe ((16,10) :: TriplingClockThreeSixEight.banned) 38 38 t a s = true :=
  gSafe_of_coarsens joint_coarsens_six_eight t a s h

/-- Only this direction holds: a full obstruction at the decider rank implies one at the merged
rank.  An obstruction at the merged rank gives nothing at the decider rank. -/
theorem kill_six_eight_to_joint
    (kill : ∀ t : NCover, gSafe ((16,10) :: TriplingClockThreeSixEight.banned) 38 38 t 2 1 = false)
    (t : NCover) : gSafe jointAmended 38 38 t 2 1 = false := by
  cases h : gSafe jointAmended 38 38 t 2 1 with
  | false => rfl
  | true => exact absurd (gSafe_joint_to_six_eight t 2 1 h) (by rw [kill t]; simp)

/-- The landed fork-free obstruction, carried to the merged 37-class rank: no fork-free `NCover`
is accepted at wallet 38n once the whole clock-two class `10 mod 16` is charged on top of the
merged rank either. -/
theorem kill_joint_of_nofork (t : NCover) (hn : TriplingIntervalGermTree.NoFork t) :
    gSafe jointAmended 38 38 t 2 1 = false := by
  have h6 := TriplingIntervalGermTree.kill_six_eight t hn
  cases h : gSafe jointAmended 38 38 t 2 1 with
  | false => rfl
  | true => exact absurd (gSafe_joint_to_six_eight t 2 1 h) (by rw [h6]; simp)

#print axioms gSafe_of_coarsens
#print axioms joint_coarsens_six_eight
#print axioms gSafe_joint_to_six_eight
#print axioms kill_six_eight_to_joint
#print axioms kill_joint_of_nofork

end CollatzConjecture.TriplingChargedClassListTransfer

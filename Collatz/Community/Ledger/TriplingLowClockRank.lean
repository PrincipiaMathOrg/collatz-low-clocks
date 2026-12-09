import Mathlib
import Collatz.Community.Ledger.TriplingTowerForkRoute
import Collatz.Community.Ledger.TriplingIntervalChargedExcept
import Collatz.Ledger.WeightedTriplingClosure

/-! # One rank whose only uncharged parents have clock 2, 3 or 4

`banned` lists 27 residue classes: the nine classes of the earlier light test, `55 mod 72`,
every multiple of 128, the fourteen classes of the parents `2^d u` (`d ≤ 6`, `u` odd) with
`3^(d+2) u` or `3^(d+3) u` congruent to 1 modulo 32 (clock at least 5), and the two classes of
the profiles `(3;6,9)` and `(4;6,9)`.  A number is `Free` when it lies in none of them, and

`rank n = n` for free `n`, `rank n = 152 n` otherwise.

* `charged`: a parent `B` with `152 B ≤ R` agrees with `9 B - 1` as soon as the 38-interval
  holds below `R` (`B` and `4 B - 1` are in the interval and `4 B - 1 → 6 B - 1 → 9 B - 1`).
* `lowSafe_sound`, `interval`: a cover tree with plain and tower-fork leaves whose gates are bought
  only at forms avoiding every banned class gives the 38-interval at any rank with `Prices`.
* `agreement`, `collatz`: given such a tree (`Certified`), the tripling comparison at the free
  admitted parents, each with the induction hypothesis below its own rank, gives the comparison
  at every admitted parent, hence `ReachesOne n` for every positive `n`.

The free admitted parents are exactly the parents of the 36 profiles of clocks 2, 3 and 4:
`(2;d,D)` for `1 ≤ d ≤ 6`, and for clocks 3 and 4 the profiles `(0,3)`, `(d,d+2)`, `(d,d+3)` for
`1 ≤ d ≤ 5` and `(6,8)`, outside the nine light classes. -/

namespace CollatzConjecture.TriplingLowClockRank
open TriplingAffineRoute TriplingTowerForkRoute
open private follow finish small from Collatz.Community.Ledger.TriplingTowerForkRoute
open private small_sound finish_sound walk_label test_mod from Collatz.Community.Ledger.TriplingTowerForkRoute

/-- The residue classes `(modulus, residue)` at which no gate is bought. -/
def banned : List (ℕ × ℕ) :=
  [(4,1),(8192,2031),(262144,194543),(4782969,1),(4782969,4782952),
   (1099511627776,1099511627759),(1099511627776,1099511627768),
   (1099511627776,1099511627775),(1099511627776,0),(72,55),(128,0),
   (32,25),(32,19),(64,38),(64,34),(128,68),(128,108),(256,216),(256,72),
   (512,144),(512,48),(1024,96),(1024,32),(2048,64),(2048,704),(1024,192),(2048,1728)]

/-- A number in none of the banned classes. -/
def Free (n : ℕ) : Prop := ∀ c ∈ banned, n % c.1 ≠ c.2

instance (n : ℕ) : Decidable (Free n) := by unfold Free; infer_instance

/-- Free numbers cost themselves; every other number costs 152 times itself. -/
def rank (n : ℕ) : ℕ := if Free n then n else 152*n

/-- An affine form all of whose values are free. -/
def permit (x : Form) : Bool :=
  banned.all (fun c => TriplingIntervalChargedExcept.avoids x c.1 c.2)

theorem permit_free {x : Form} (h : permit x=true) (k : ℕ) : Free (value x k) := by
  intro c hc
  exact TriplingIntervalChargedExcept.avoids_sound (List.all_eq_true.mp h c hc) k

/-- The only price the interval needs: a permitted form costs at most its value. -/
def Prices (V : ℕ → ℕ) : Prop := ∀ x k, permit x=true → V (value x k) ≤ value x k

theorem rank_free {n : ℕ} (h : Free n) : rank n=n := by rw [rank,if_pos h]

theorem rank_charged {n : ℕ} (h : ¬Free n) : rank n=152*n := by rw [rank,if_neg h]

theorem prices : Prices rank := fun x k h => (rank_free (permit_free h k)).le

/-- Strong induction on any rank. -/
theorem agreement_of_rank_step {P : ℕ → Prop} {V : ℕ → ℕ}
    (step : ∀ b, 0<b → b%9=1 → TriplingAgreementBelowWith V P b → (P b ↔ P (9*b-1)))
    {b : ℕ} (hb : 0<b) (hb9 : b%9=1) : P b ↔ P (9*b-1) := by
  have key : ∀ m b, V b < m → 0<b → b%9=1 → (P b ↔ P (9*b-1)) := by
    intro m
    induction m with
    | zero => intro b h; exact absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro b h pb adm
      exact step b pb adm (fun c pc admc lt => ih c (lt.trans_le (Nat.le_of_lt_succ h)) pc admc)
  exact key (V b+1) b (Nat.lt_succ_self _) hb hb9

/-- A parent charged by the factor 152 needs no word. -/
theorem charged {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {R B : ℕ}
    (pos : 0<B) (fund : 152*B≤R) (interval : ∀ n, 0<n → 38*n<R → (P n ↔ P 1)) :
    P B ↔ P (9*B-1) := by
  have low := interval B pos (by omega)
  have high := interval (4*B-1) (by omega) (by omega)
  have odd1 : ¬Even (4*B-1) := by rw [Nat.not_even_iff_odd,Nat.odd_iff]; omega
  have odd2 : ¬Even (6*B-1) := by rw [Nat.not_even_iff_odd,Nat.odd_iff]; omega
  have s1 : shortcutStep (4*B-1)=6*B-1 := by rw [shortcutStep,if_neg odd1]; omega
  have s2 : shortcutStep (6*B-1)=9*B-1 := by rw [shortcutStep,if_neg odd2]; omega
  have a := hp (4*B-1)
  have b := hp (6*B-1)
  rw [s1] at a
  rw [s2] at b
  exact low.trans (high.symm.trans (a.trans b))

def lowPay (A S : ℕ) (x : Form) : Bool := permit x && small A S 1 x

def lowPlain (a s F den : ℕ) (word : String) : Bool :=
  finish (F*a) (F*s) den (follow (lowPay (F*a) (F*s)) (a,s) (digits word))

def lowFork (a s F den : ℕ) (pre left right : String) : Bool :=
  let fee := lowPay (F*a) (F*s)
  let doneWord := fun x w => finish (F*a) (F*s) den (follow fee x (digits w))
  match follow fee (a,s) (digits pre) with
  | none => false
  | some x => decide (x.1%2=1 ∧ x.2%2=0) &&
      doneWord ((x.1-1)/2,x.2/2) left && doneWord (2*x.1+1,2*x.2) right

/-- The cover test: plain words, tower forks, binary and ternary splits. -/
def lowSafe (F den : ℕ) : Cover → ℕ → ℕ → Bool
  | .word w, a, s => lowPlain a s F den w
  | .fork p l r, a, s => lowFork a s F den p l r
  | .two l r, a, s => lowSafe F den l a (2*s) && lowSafe F den r (a+s) (2*s)
  | .three l m r, a, s =>
      lowSafe F den l a (3*s) && lowSafe F den m (a+s) (3*s) && lowSafe F den r (a+2*s) (3*s)

private theorem low_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {V : ℕ → ℕ} (price : Prices V) {B Ab Sb k : ℕ}
    (budget : Ab+Sb*k ≤ V B) (below : TriplingAgreementBelowWith V P B)
    {x y : Form} {w : List ℕ} (h : follow (lowPay Ab Sb) x w=some y) :
    P (value x k) ↔ P (value y k) := by
  apply walk_label hp _ w x y h
  intro c hc hm paid
  obtain ⟨ok,sz⟩ := Bool.and_eq_true_iff.mp paid
  have strict : 1*value c k < Ab+Sb*k := small_sound sz k
  rw [one_mul] at strict
  exact below _ hc hm ((price c k ok).trans_lt (strict.trans_le budget))

private theorem lowPlain_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {V : ℕ → ℕ} (price : Prices V) {B a s F den k : ℕ} {w : String}
    (h : lowPlain a s F den w=true) (budget : F*(a+s*k) ≤ V B)
    (below : TriplingAgreementBelowWith V P B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  rw [show F*(a+s*k)=F*a+F*s*k by ring] at budget ⊢
  obtain ⟨x,hx,pos,fee⟩ := finish_sound h k
  exact ⟨value x k,pos,fee,low_label hp price budget below hx⟩

private theorem lowFork_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {V : ℕ → ℕ} (price : Prices V) {B a s F den k : ℕ} {pre wa wb : String}
    (h : lowFork a s F den pre wa wb=true) (budget : F*(a+s*k) ≤ V B)
    (below : TriplingAgreementBelowWith V P B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  rw [show F*(a+s*k)=F*a+F*s*k by ring] at budget ⊢
  unfold lowFork at h
  cases hx : follow (lowPay (F*a) (F*s)) (a,s) (digits pre) with
  | none => simp [hx] at h
  | some x =>
    simp only [hx,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨odd,even⟩,fa⟩,fb⟩ := h
    have first : P (a+s*k) ↔ P (value x k) := low_label hp price budget below hx
    have vodd : value x k%2=1 := test_mod x.1 x.2 k 2 1 odd even
    obtain ⟨ya,hya,posa,feea⟩ := finish_sound fa k
    obtain ⟨yb,hyb,posb,feeb⟩ := finish_sound fb k
    have la := low_label hp price budget below hya
    have lb := low_label hp price budget below hyb
    have va : value ((x.1-1)/2,x.2/2) k=(value x k-1)/2 := by
      change (x.1-1)/2+x.2/2*k=(x.1+x.2*k-1)/2
      have hs : x.2*k=2*(x.2/2*k) := by
        rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero even)]
      rw [hs]; omega
    have vb : value (2*x.1+1,2*x.2) k=2*value x k+1 := by
      change 2*x.1+1+2*x.2*k=2*(x.1+x.2*k)+1
      ring
    rw [va] at la
    rw [vb] at lb
    rcases tower_fork hp vodd with t|t
    · exact ⟨value ya k,posa,feea,first.trans (t.trans la)⟩
    · exact ⟨value yb k,posb,feeb,first.trans (t.trans lb)⟩

/-- Every point of an accepted cover descends under the budget. -/
theorem lowSafe_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {V : ℕ → ℕ} (price : Prices V) {B F den : ℕ}
    (below : TriplingAgreementBelowWith V P B)
    (t : Cover) (a s k : ℕ) (h : lowSafe F den t a s=true) (budget : F*(a+s*k) ≤ V B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  induction t generalizing a s k with
  | word w =>
    simp only [lowSafe] at h
    exact lowPlain_sound hp price h budget below
  | fork p wa wb =>
    simp only [lowSafe] at h
    exact lowFork_sound hp price h budget below
  | two l r hl hr =>
    simp only [lowSafe,Bool.and_eq_true] at h
    obtain ⟨j,e⟩ : ∃ j, k=2*j ∨ k=2*j+1 := ⟨k/2,by omega⟩
    rcases e with e|e
    · have eq : a+s*k=a+(2*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hl _ _ _ h.1 budget
    · have eq : a+s*k=a+s+(2*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hr _ _ _ h.2 budget
  | three l m r hl hm hr =>
    simp only [lowSafe,Bool.and_eq_true] at h
    obtain ⟨j,e⟩ : ∃ j, k=3*j ∨ k=3*j+1 ∨ k=3*j+2 := ⟨k/3,by omega⟩
    rcases e with e|e|e
    · have eq : a+s*k=a+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hl _ _ _ h.1.1 budget
    · have eq : a+s*k=a+s+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hm _ _ _ h.1.2 budget
    · have eq : a+s*k=a+2*s+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hr _ _ _ h.2 budget

/-- A cover of every integer at least two, each leaf descending with constant 38 and buying
gates only at permitted forms. -/
def Certified : Prop := ∃ t : Cover, lowSafe 38 38 t 2 1=true

/-- The 38-interval at any rank with the free prices. -/
theorem interval (cert : Certified) {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices V)
    {B n : ℕ} (below : TriplingAgreementBelowWith V P B)
    (pos : 0<n) (fee : 38*n<V B) : P n ↔ P 1 := by
  obtain ⟨t,ht⟩ := cert
  apply TriplingAffineRoute.initial_segment_of_integer_descent (N:=n) ?_ n pos le_rfl
  intro x hx bound
  have e : 2+1*(x-2)=x := by omega
  have budget : 38*(2+1*(x-2)) ≤ V B := by
    rw [e]
    exact ((Nat.mul_le_mul_left 38 bound).trans_lt fee).le
  obtain ⟨y,ypos,ylt,lab⟩ := lowSafe_sound hp price below t 2 1 (x-2) ht budget
  rw [e] at ylt lab
  exact ⟨y,ypos,by omega,lab⟩

/-- Every admitted parent that is not free is closed by the interval at `rank`. -/
theorem charged_agreement (cert : Certified) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ} (pos : 0<B) (heavy : ¬Free B)
    (below : TriplingAgreementBelowWith rank P B) : P B ↔ P (9*B-1) :=
  charged hp pos (rank_charged heavy).ge
    (fun _ pn fee => interval cert hp prices below pn fee)

/-- The comparisons at the free parents, each under induction below its own rank, give the
comparison at every admitted parent. -/
theorem agreement (cert : Certified) {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (callback : ∀ b, 0<b → b%9=1 → Free b →
      TriplingAgreementBelowWith rank P b → (P b ↔ P (9*b-1)))
    {b : ℕ} (pos : 0<b) (adm : b%9=1) : P b ↔ P (9*b-1) := by
  refine agreement_of_rank_step (V:=rank) ?_ pos adm
  intro c pc ac below
  by_cases free : Free c
  · exact callback c pc ac free below
  · exact charged_agreement cert hp pc free below

/-- The whole conjecture from the free parents (clocks 2, 3 and 4) at the one rank. -/
theorem collatz (cert : Certified)
    (callback : ∀ b, 0<b → b%9=1 → Free b →
      TriplingAgreementBelowWith rank ReachesOne b → (ReachesOne b ↔ ReachesOne (9*b-1)))
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact collatz_of_shallow_weighted_tripling
    (fun b hb hb9 _ _ => agreement cert hp callback hb hb9) n pos

#print axioms charged
#print axioms lowSafe_sound
#print axioms interval
#print axioms agreement
#print axioms collatz
end CollatzConjecture.TriplingLowClockRank

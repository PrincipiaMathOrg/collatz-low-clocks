import Collatz.Community.Ledger.TriplingChargedClassRank

/-! Recursive tower forks with a FIXED original affine wallet and terminal
target. Canonical comparison labels, words, fork disjunction and prices are
imported unchanged. Motivated by five exact residual(3;2,5) interval cells.
GPT-6.1-Sol. No assertion that a whole profile or global interval closes. -/
namespace CollatzConjecture.TriplingNestedOriginalWallet
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open private follow finish finish_sound test_mod from
  Collatz.Community.Ledger.TriplingTowerForkRoute
open private g_label from Collatz.Community.Ledger.TriplingChargedClassRank

inductive Program where
  | word (w : List ℕ)
  | fork (pre : List ℕ) (left right : Program)

/-- A and S are the ORIGINAL wallet, unchanged inside every fork arm. -/
def check (bl : List (ℕ×ℕ)) (A S den : ℕ) : Program → Form → Bool
  | .word w, x => finish A S den (follow (pay bl A S) x w)
  | .fork pre l r, x =>
      match follow (pay bl A S) x pre with
      | none => false
      | some y => decide (y.1%2=1 ∧ y.2%2=0) &&
          check bl A S den l ((y.1-1)/2,y.2/2) &&
          check bl A S den r (2*y.1+1,2*y.2)

/-- Arbitrary nested forks use the SAME original-parent Below. No induction
at an intermediate label or larger parent is assumed. -/
theorem sound {bl : List (ℕ×ℕ)} {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (prices : Prices bl V)
    {B A S den k : ℕ} (below : TriplingAgreementBelowWith V P B)
    (budget : A+S*k≤V B) (t : Program) (x : Form)
    (pass : check bl A S den t x=true) :
    ∃ y, 0<y ∧ den*y<A+S*k ∧ (P (value x k) ↔ P y) := by
  induction t generalizing x with
  | word w =>
      obtain ⟨z,followed,pos,small⟩ := finish_sound pass k
      exact ⟨value z k,pos,small,g_label hp prices budget below followed⟩
  | fork pre l r ihl ihr =>
      cases followed : follow (pay bl A S) x pre with
      | none => simp [check,followed] at pass
      | some z =>
          simp only [check,followed,Bool.and_eq_true,decide_eq_true_eq] at pass
          obtain ⟨⟨⟨odd,even⟩,left⟩,right⟩ := pass
          have first := g_label hp prices budget below followed
          have zodd : value z k%2=1 := test_mod z.1 z.2 k 2 1 odd even
          obtain ⟨a,posa,smalla,la⟩ := ihl _ left
          obtain ⟨b,posb,smallb,lb⟩ := ihr _ right
          have va : value ((z.1-1)/2,z.2/2) k=(value z k-1)/2 := by
            change (z.1-1)/2+z.2/2*k=(z.1+z.2*k-1)/2
            have hs : z.2*k=2*(z.2/2*k) := by
              rw [←Nat.mul_assoc,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero even)]
            rw [hs]
            omega
          have vb : value (2*z.1+1,2*z.2) k=2*value z k+1 := by
            change 2*z.1+1+2*z.2*k=2*(z.1+z.2*k)+1
            ring
          rw [va] at la
          rw [vb] at lb
          rcases tower_fork hp zodd with choice|choice
          · exact ⟨a,posa,smalla,first.trans (choice.trans la)⟩
          · exact ⟨b,posb,smallb,first.trans (choice.trans lb)⟩

#print axioms sound

/-- The exact common ten-index mask plus the entire(3;2,5) charge. -/
def marks : List (ℕ×ℕ) :=
  [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),
   (576,136),(576,172),(576,280),(576,460)]

/-- Two genuinely nested witnesses plus two ordinary word witnesses.
The second row subsumes four formerly separate M10 terminal progressions. -/
def examples : List (ℕ×ℕ×Program) := [
(449215,663552,(.fork [2,2,2,2,2,2,1,2,1,2,2,1,1,3] (.word []) (.fork [2,2,0,0,0,0,3,0,3,0,0,3,3,0,3,5,1,2,1,1,1,2,2,2,1,1,3] (.word []) (.word [2,2,2,0,0,0,0,0,0,3,3,0,3,3,5,1,1,2,2,2,1,1,1,1,1])))),
(23929279,30233088,(.fork [2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,0,4,2,1,1,3,0,3,3,0,0,0,3,5,1] (.word [2,1,1]) (.fork [0,0,3,3,3,3,0,3,3] (.word [2,1,1]) (.word [2,2,5,1,3])))),
(138916479,169869312,(.word [2,0,4,2,1,1,2,1,2,2,2,1,1,2,1,1,2,1,2,0,0,3,3,0,0,3,0,0,0,0,0,3,3,3,0,3,3,3,3,0,3,5,1,2,1,1,3])),
(12288639,31850496,(.word [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,2,1,1,3,0,3,3,0,4,2,1,1,1,2,1,2,2,1,2,0,0,3,5,1,2,2,2,2,1,1,3,0,3,3,3,0,0,3,5,1]))
]

theorem examples_checked : examples.all
    (fun r => check marks (38*r.1) (38*r.2.1) 38 r.2.2 (r.1,r.2.1))=true := by
  decide +kernel

/-- All cofactors, SAME original Below, and actual canonical Prices. -/
theorem examples_sound {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (prices : Prices marks V)
    {B a s k : ℕ} {t : Program} (member : (a,s,t) ∈ examples)
    (below : TriplingAgreementBelowWith V P B) (budget : 38*(a+s*k)≤V B) :
    ∃ y, 0<y ∧ y<a+s*k ∧ (P (a+s*k) ↔ P y) := by
  have good := List.all_eq_true.mp examples_checked (a,s,t) member
  have room : 38*a+(38*s)*k≤V B := by nlinarith [budget]
  obtain ⟨y,pos,small,same⟩ := sound hp prices below room t (a,s) good
  exact ⟨y,pos,by nlinarith,same⟩

#print axioms examples_checked
#print axioms examples_sound

/-- Also retain the complete(2;3,6) charge when combining current work. -/
def commonMarks : List (ℕ×ℕ) := marks ++ [(576,424)]

theorem common_examples_checked : examples.all
    (fun r => check commonMarks (38*r.1) (38*r.2.1) 38 r.2.2 (r.1,r.2.1))=true := by
  decide +kernel

/-- The SAME four progressions survive both proposed whole-profile charges. -/
theorem common_examples_sound {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (prices : Prices commonMarks V)
    {B a s k : ℕ} {t : Program} (member : (a,s,t) ∈ examples)
    (below : TriplingAgreementBelowWith V P B) (budget : 38*(a+s*k)≤V B) :
    ∃ y, 0<y ∧ y<a+s*k ∧ (P (a+s*k) ↔ P y) := by
  have good := List.all_eq_true.mp common_examples_checked (a,s,t) member
  have room : 38*a+(38*s)*k≤V B := by nlinarith [budget]
  obtain ⟨y,pos,small,same⟩ := sound hp prices below room t (a,s) good
  exact ⟨y,pos,by nlinarith,same⟩

#print axioms common_examples_checked
#print axioms common_examples_sound

end CollatzConjecture.TriplingNestedOriginalWallet

import Collatz.Community.Ledger.HeightOneDyadicRefinement
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

namespace CollatzConjecture.OneFamilySparseDyadicRefinement

open HeightOneDyadicRefinement (Bought)
open HeightOneSparseJacobiOriginal (Accepts actual_membership)
open OneFamilyChainEndToEnd (V label_iterate)
open TriplingOneFamilySparseRequests
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)

private theorem port {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B z : ℕ} (below : TriplingAgreementBelowWith V P B)
    (hit : ∃ n, 0 < shortcutStep^[n] z ∧ 2^18 * shortcutStep^[n] z ≤ B) : P z ↔ P 1 := by
  obtain ⟨n,pos,fee⟩ := hit
  have price : 196609 * shortcutStep^[n] z ≤ B :=
    (Nat.mul_le_mul_right _ (by decide : 196609 ≤ 2^18)).trans fee
  have rank_bound : B ≤ V B := by unfold V rank; split <;> omega
  exact (label_iterate inv n z).trans
    (interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below pos (price.trans rank_bound))

/-- On an actual fourth-residual buyer, any two forward interval purchases have
at least one clock beyond that buyer's original forward horizon. -/
theorem residual_requires_late {B l u : ℕ} (form : B=10+144*(B/144))
    (res : Residual4 B)
    (pl : 0<shortcutStep^[l] B) (cl : 196609*shortcutStep^[l] B≤B)
    (pu : 0<shortcutStep^[u] (9*B-1)) (cu : 196609*shortcutStep^[u] (9*B-1)≤B) :
    B.log2+1 < max l u := by
  by_contra! early
  have apply_forward (z n : ℕ) (hn : n≤B.log2+1) (pos : 0<shortcutStep^[n] z)
      (fee : 196609*shortcutStep^[n] z≤B) : ResistantTwoBlockNative.forwardCheck B z=true := by
    simp only [ResistantTwoBlockNative.forwardCheck,List.any_eq_true,List.mem_range,decide_eq_true_eq]
    exact ⟨n,by omega,pos,fee⟩
  have lo := apply_forward B l ((le_max_left l u).trans early) pl cl
  have hi := apply_forward (9*B-1) u ((le_max_right l u).trans early) pu cu
  have improved : TriplingExactWordDecision.improved (B/144)=true := by
    unfold TriplingExactWordDecision.improved
    simp only [← form,lo,hi,Bool.true_or,Bool.true_and]
  have extended : TriplingShortAncestorResidual.extended (B/144)=true := by
    simp [TriplingShortAncestorResidual.extended,improved]
  change (TriplingSymmetricResidual.test (B/144) || TriplingFullHorizonResidual.fullPair (B/144)) = false at res
  simp [TriplingSymmetricResidual.test,extended] at res

/-- A child with period divisible by 2^m, bought by two fixed forward clocks at
most m, has at most one fourth-residual representative. -/
theorem fixed_clocks_first {a d m j l u : ℕ} (pd : 0<d)
    (B : ℕ) (shape : B=a+2^m*d*j) (form : B=10+144*(B/144)) (res : Residual4 B)
    (time : max l u ≤ m)
    (pl : 0<shortcutStep^[l] B) (cl : 196609*shortcutStep^[l] B≤B)
    (pu : 0<shortcutStep^[u] (9*B-1)) (cu : 196609*shortcutStep^[u] (9*B-1)≤B) :
    j=0 := by
  by_contra nonzero
  have factor : 1≤d*j := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) nonzero)
  have power : 2^m≤B := calc
    _ ≤ 2^m*(d*j) := by simpa using Nat.mul_le_mul_left (2^m) factor
    _ ≤ B := by rw [shape,← Nat.mul_assoc]; omega
  have nz : B≠0 := (lt_of_lt_of_le (by positivity : 0<2^m) power).ne'
  have logbound := (Nat.le_log2 nz).mpr power
  have late := residual_requires_late form res pl cl pu cu
  omega

/-- Both original interval labels at the same buyer and its actual rank. -/
theorem payment {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (hit : Bought 18 B) (below : TriplingAgreementBelowWith V P B) :
    (P B ↔ P 1) ∧ (P (9*B-1) ↔ P 1) :=
  ⟨port inv below hit.lower,port inv below hit.upper⟩

theorem original {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (hit : Bought 18 B) (below : TriplingAgreementBelowWith V P B) : Q P B := by
  obtain ⟨lo,hi⟩ := payment inv hit below
  exact lo.trans hi.symm

def width (s : ℕ) := (s+18)+(s+(s+18)+(18+4))

/-- The new digit block depends only on the progression. It works for every subsequent
cofactor, each shortcut-invariant predicate and the original Below at that buyer. -/
theorem every_progression (c d s : ℕ) (pc : 0<c) (odd : d%2=1) :
    ∃ r<2^(width s), ∀ u, let B := c+2^s*d*(r+2^(width s)*u)
      Bought 18 B ∧ ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith V P B → Q P B := by
  obtain ⟨r,hr,all⟩ := HeightOneDyadicRefinement.both_ports c d s 18 pc odd
  exact ⟨r,hr,fun u => ⟨all u,fun _ inv below => original inv (all u) below⟩⟩

/-- On the same funded child, the original fourth-residual test can retain only
its first physical buyer. The clocks come from the construction itself. -/
theorem every_progression_guard (c d s : ℕ) (pc : 0<c) (odd : d%2=1) :
    ∃ r<2^(width s), ∀ j, let B := c+2^s*d*(r+2^(width s)*j)
      Bought 18 B ∧ (B=10+144*(B/144) → Residual4 B → j=0) := by
  obtain ⟨r,hr,all⟩ := HeightOneDyadicRefinement.both_ports_at c d s 18 pc odd
  refine ⟨r,hr,?_⟩
  intro j
  let B := c+2^s*d*(r+2^(width s)*j)
  have hit : HeightOneDyadicRefinement.BoughtAt 18 (s+(s+18)) (s+width s) B := by
    simpa only [B,width,Nat.add_assoc] using all j
  refine ⟨⟨⟨_,hit.lower⟩,⟨_,hit.upper⟩⟩,?_⟩
  intro physical res
  have base : B=(c+2^s*d*r)+2^(s+width s)*d*j := by dsimp [B];rw [pow_add];ring
  have clocks : max (s+(s+18)) (s+width s) ≤ s+width s := by unfold width;omega
  have price (x : ℕ) (paid : 2^18*x≤B) :
      196609*x≤B := (Nat.mul_le_mul_right _ (by decide : 196609≤2^18)).trans paid
  exact fixed_clocks_first (by omega) B base physical res clocks hit.lower.1 (price _ hit.lower.2)
    hit.upper.1 (price _ hit.upper.2)

/-- Fixed-charge support at the physical buyer degree for a binary/ternary input progression. -/
theorem charged_progression (c s e : ℕ) (pc : 0<c) :
    ∃ r<2^(width s), ∀ B,
      Accepts B (c+2^s*3^e*r) (2^(s+width s)*3^e) →
      Bought 18 B := by
  have odd : 3^e % 2=1 := by induction e with
    | zero => rfl
    | succ e ih => simp [pow_succ,Nat.mul_mod,ih]
  obtain ⟨r,hr,all⟩ := HeightOneDyadicRefinement.both_ports c (3^e) s 18 pc odd
  refine ⟨r,hr,?_⟩
  intro B coef
  obtain ⟨u,hu⟩ := (actual_membership B _ (s+width s) e).mp coef
  have eqn : B=c+2^s*3^e*(r+2^(width s)*u) := by rw [hu,pow_add]; ring
  exact eqn ▸ all u

theorem residual : StepOn Residual4 ↔ StepOn (fun B => Residual4 B ∧ ¬Bought 18 B) := by
  constructor
  · intro step P inv B pos live guard below
    exact step P inv B pos live guard.1 below
  · intro step P inv B pos live guard below
    by_cases hit : Bought 18 B
    · exact original inv hit below
    · exact step P inv B pos live ⟨guard,hit⟩ below

#print axioms fixed_clocks_first
#print axioms every_progression_guard
#print axioms residual_requires_late
#print axioms payment
#print axioms original
#print axioms every_progression
#print axioms charged_progression
#print axioms residual

end CollatzConjecture.OneFamilySparseDyadicRefinement

import Collatz.Community.Ledger.TriplingFullHorizonResidual

namespace CollatzConjecture.OneFamilySourcePathReduction

open TriplingOneFamilySparseRequests
open TriplingMersenneSupport (paperRequests S)
open OneFamilyChainEndToEnd (V)

def Live (n : ℕ) : Prop := drops n n.size n=false

/-- Physical source of a cheaper request and its literal original admission data. -/
structure Issued (L : List RequestRay) (n d : ℕ) : Prop where
  witness : ∃ r ∈ L, ∃ t, source r t=n ∧ parent r t=d ∧
    0<r.parentStride ∧ 0<d ∧ d%144=10

/-- Four rules for finite paths with an explicit natural-number step.
The concrete ledger path specializes this parameter to its physical shortcut. -/
inductive PathWith (step : ℕ → ℕ) (L : List RequestRay) (n cap : ℕ) : ℕ → ℕ → Prop where
  | ordinary {x y i j} : step^[i] x=step^[j] y → PathWith step L n cap x y
  | ticket {d} : Issued L n d → d<cap → PathWith step L n cap d (9*d-1)
  | symm {x y} : PathWith step L n cap x y → PathWith step L n cap y x
  | trans {x y z} : PathWith step L n cap x y → PathWith step L n cap y z → PathWith step L n cap x z


/-- Finite physical paths through strictly cheaper occurrences from the given source. -/
abbrev Path := PathWith shortcutStep

namespace Path

abbrev ordinary := @PathWith.ordinary shortcutStep
abbrev ticket := @PathWith.ticket shortcutStep
abbrev symm := @PathWith.symm shortcutStep
abbrev trans := @PathWith.trans shortcutStep
abbrev rec := @PathWith.rec shortcutStep
abbrev casesOn := @PathWith.casesOn shortcutStep
abbrev recOn := @PathWith.recOn shortcutStep
abbrev below := @PathWith.below shortcutStep
abbrev below.ordinary := @PathWith.below.ordinary shortcutStep
abbrev below.ticket := @PathWith.below.ticket shortcutStep
abbrev below.symm := @PathWith.below.symm shortcutStep
abbrev below.trans := @PathWith.below.trans shortcutStep
abbrev below.rec := @PathWith.below.rec shortcutStep
abbrev below.casesOn := @PathWith.below.casesOn shortcutStep
abbrev brecOn := @PathWith.brecOn shortcutStep

end Path

private theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (n h : ℕ) : P n ↔ P (shortcutStep^[h] n) := by
  induction h generalizing n with
  | zero => exact Iff.rfl
  | succ h ih => rw [Function.iterate_succ_apply]; exact (inv n).trans (ih _)

theorem labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L n c x y} (path : Path L n c x y)
    (available : ∀ d, Issued L n d → d<c → Q P d) : P x ↔ P y := by
  induction path with
  | @ordinary x y i j meet =>
    have h := along inv x i
    rw [meet] at h
    exact h.trans (along inv y j).symm
  | ticket issued earlier => exact available _ issued earlier
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem kept_of_issued {d n : ℕ} (issued : Issued paperRequests n d) (live : Live n) :
    S d := by
  obtain ⟨r,mem,t,src,eq,stride,_,modulo⟩ := issued.witness
  subst d
  exact sparse_of_request mem stride modulo (src ▸ live)

theorem pay_path {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {c n} (kept : S c) (live : Live n) (path : Path paperRequests n c c (9*c-1))
    (below : TriplingAgreementBelowWith V P c) : Q P c := by
  apply labels inv path
  intro d issued small
  obtain ⟨_,_,_,_,_,_,positive,modulo⟩ := issued.witness
  apply below d positive (by omega)
  have cd : V c=c := rank_at_sparse kept
  have dd : V d=d := rank_at_sparse (kept_of_issued issued live)
  simpa only [cd,dd] using small

def HasPath (c : ℕ) : Prop :=
  ∃ n, Live n ∧ Path paperRequests n c c (9*c-1)

theorem residual_iff (R : ℕ → Prop) :
    OneFamilyResidual.StepOn R ↔ OneFamilyResidual.StepOn (fun c => R c ∧ ¬HasPath c) := by
  constructor
  · exact fun paid P inv c pc sc hc low => paid P inv c pc sc hc.1 low
  · intro rest P inv c pc sc rc low
    by_cases proof : HasPath c
    · obtain ⟨n,lv,trace⟩ := proof
      exact pay_path inv sc lv trace low
    · exact rest P inv c pc sc ⟨rc,proof⟩ low

/-- Removing callbacks simultaneously preserves the source descent rule even if a
replacement itself uses removed callbacks. Strictly smaller physical parents
give the well-founded induction inside the one current source. -/
theorem prune_rule {L keep : List RequestRay} (rule : SourceRule L)
    (cover : ∀ r ∈ L, ∀ t, Live (source r t) → r ∉ keep →
      Path L (source r t) (parent r t) (parent r t) (9*parent r t-1)) :
    SourceRule keep := by
  intro P inv n gt requests
  by_cases live : Live n
  · apply rule P inv n gt
    have supply : ∀ d, ∀ r∈L, ∀ t, source r t=n → parent r t=d → Q P d := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro r mem t src goal
        by_cases kept : r ∈ keep
        · exact goal ▸ requests r kept t src
        · have route := cover r mem t (src ▸ live) kept
          rw [src,goal] at route
          apply labels inv route
          intro smaller issued lt
          obtain ⟨s,sm,u,ss,sp,_⟩ := issued.witness
          exact ih smaller lt s sm u ss sp
    exact fun r h t eq => supply _ r h t eq rfl
  · have drop : drops n n.size n=true := by
      cases h : drops n n.size n <;> simp_all [Live]
    exact drops_sound inv n _ _ drop

end CollatzConjecture.OneFamilySourcePathReduction

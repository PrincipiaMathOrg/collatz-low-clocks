import Collatz.Community.Ledger.OneFamilyResidual

/-! Pointwise completeness for the original sparse-parent graph.
William Blount's bounded graph (n-1effc94bb5) supplies the edge types.
This module takes the union over all finite heights and proves the converse:
if every invariant label respecting the literal Below agrees on the two arms,
then there is a finite derivation at some height. No height bound in terms of
the parent is assumed. -/

namespace CollatzConjecture.OriginalFinitePathCompleteness

open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd

abbrev upper (c : ℕ) := 9*c-1

/-- Finite proofs of connectivity, with every vertex positive and at most M. -/
inductive Path (B M : ℕ) : ℕ → ℕ → Prop where
  | refl (x : ℕ) : 0 < x → x ≤ M → Path B M x x
  | ordinary (x : ℕ) : 0 < x → x ≤ M → shortcutStep x ≤ M → Path B M x (shortcutStep x)
  | earlier (c : ℕ) : TriplingMersenneSupport.S c → 0 < c → c < B →
      c ≤ M → upper c ≤ M → Path B M c (upper c)
  | wallet (y : ℕ) : 0 < y → 196609*y ≤ B → 1 ≤ M → y ≤ M → Path B M 1 y
  | symm {x y : ℕ} : Path B M x y → Path B M y x
  | trans {x y z : ℕ} : Path B M x y → Path B M y z → Path B M x z

theorem Path.lift {B M N x y : ℕ} (p : Path B M x y) (bound : M ≤ N) : Path B N x y := by
  induction p with
  | refl x hx hM => exact .refl x hx (hM.trans bound)
  | ordinary x hx hM ht => exact .ordinary x hx (hM.trans bound) (ht.trans bound)
  | earlier c hs hc hB hM hu => exact .earlier c hs hc hB (hM.trans bound) (hu.trans bound)
  | wallet y hy fee h1 hM => exact .wallet y hy fee (h1.trans bound) (hM.trans bound)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

def Connected (B x y : ℕ) : Prop := ∃ M, Path B M x y

theorem Connected.symm {B x y : ℕ} (h : Connected B x y) : Connected B y x := by
  obtain ⟨M,p⟩ := h
  exact ⟨M,p.symm⟩

theorem Connected.trans {B x y z : ℕ} (h : Connected B x y) (h' : Connected B y z) :
    Connected B x z := by
  obtain ⟨M,p⟩ := h
  obtain ⟨N,q⟩ := h'
  exact ⟨max M N, (p.lift (Nat.le_max_left ..)).trans (q.lift (Nat.le_max_right ..))⟩

theorem Path.label {B M x y : ℕ} (p : Path B M x y) (sB : TriplingMersenneSupport.S B)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P B) : P x ↔ P y := by
  have rB : V B = B := rank_at_sparse sB
  induction p with
  | refl => exact Iff.rfl
  | ordinary x _ _ _ => exact hp x
  | earlier c hs hc cb _ _ =>
    have rc : V c = c := rank_at_sparse hs
    exact below c hc (by have := sparse_profile hs; omega) (by rwa [rc,rB])
  | wallet y hy fee _ _ =>
    exact (interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds hp below hy (by change 196609*y ≤ V B; rwa [rB])).symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem transport {B a x y : ℕ} (h : Connected B x y) :
    Connected B a x ↔ Connected B a y :=
  ⟨fun hx => hx.trans h, fun hy => hy.trans h.symm⟩

private theorem component_invariant (B a : ℕ) :
    ∀ n, Connected B a n ↔ Connected B a (shortcutStep n) := by
  intro n
  by_cases pos : 0 < n
  · apply transport
    exact ⟨max n (shortcutStep n), .ordinary n pos (Nat.le_max_left ..) (Nat.le_max_right ..)⟩
  · have hz : n = 0 := by omega
    subst n
    rfl

/-- The characteristic label of a component satisfies every original Below gate,
including gates whose parents are outside S. Both arms of such a gate are
individually affordable at B. -/
theorem component_below {B : ℕ} (sB : TriplingMersenneSupport.S B) (a : ℕ) :
    TriplingAgreementBelowWith V (Connected B a) B := by
  intro c pos _ cheap
  have rB : V B = B := rank_at_sparse sB
  rw [rB] at cheap
  apply transport
  by_cases sc : TriplingMersenneSupport.S c
  · have rc : V c = c := rank_at_sparse sc
    exact ⟨max c (upper c), .earlier c sc pos (by rwa [rc] at cheap)
      (Nat.le_max_left ..) (Nat.le_max_right ..)⟩
  · have rc : V c = 9*196609*c := by
      unfold V rank
      exact ite_eq_right sc
    rw [rc] at cheap
    have paid (y : ℕ) (hy : 0 < y) (fee : 196609*y ≤ B) : Connected B 1 y :=
      ⟨max 1 y, .wallet y hy fee (Nat.le_max_left ..) (Nat.le_max_right ..)⟩
    exact (paid c pos (by omega)).symm.trans
      (paid (upper c) (by unfold upper; omega) (by unfold upper; omega))

/-- Local semantic consequence is equivalent to existence of one finite path.
The forward direction uses the label of the component containing B. -/
theorem callback_iff_finite_path {B : ℕ} (pos : 0 < B) (sB : TriplingMersenneSupport.S B) :
    (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      TriplingAgreementBelowWith V P B → Q P B) ↔ ∃ M, Path B M B (upper B) := by
  constructor
  · intro cb
    have labels := cb (Connected B B) (component_invariant B B) (component_below sB B)
    exact labels.mp ⟨B, .refl B pos le_rfl⟩
  · rintro ⟨_,p⟩ P hp below
    exact p.label sB hp below

theorem collatz_iff_finite_paths :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ B, 0 < B → TriplingMersenneSupport.S B → ∃ M, Path B M B (upper B) := by
  rw [OneFamilyPaperSourceRule.collatz_iff_stepOnS]
  constructor
  · intro h B pos sB
    exact (callback_iff_finite_path pos sB).mp (fun P hp => h P hp B pos sB)
  · intro h P hp B pos sB below
    exact (callback_iff_finite_path pos sB).mpr (h B pos sB) P hp below

/-- A submitted proof can be checked without searching for other vertices.
Its ordinary edges may reach arbitrary heights, while every purchase is
charged to the same original parent. -/
inductive Certificate where
  | stay (x : ℕ)
  | ordinary (x : ℕ)
  | earlier (c : ℕ)
  | wallet (y : ℕ)
  | reverse (p : Certificate)
  | append (p q : Certificate)

def Certificate.ends : Certificate → ℕ × ℕ
  | .stay x => (x,x)
  | .ordinary x => (x,shortcutStep x)
  | .earlier c => (c,upper c)
  | .wallet y => (1,y)
  | .reverse p => (p.ends.2,p.ends.1)
  | .append p q => (p.ends.1,q.ends.2)

def Certificate.valid (B : ℕ) : Certificate → Bool
  | .stay x | .ordinary x => decide (0 < x)
  | .earlier c => decide (0 < c ∧ c < B) &&
      sparse Nat.size TriplingMersenneSupport.paperRequests c
  | .wallet y => decide (0 < y ∧ 196609*y ≤ B)
  | .reverse p => p.valid B
  | .append p q => p.valid B && q.valid B && decide (p.ends.2 = q.ends.1)

theorem Certificate.sound (B : ℕ) (p : Certificate) (ok : p.valid B = true) :
    Connected B p.ends.1 p.ends.2 := by
  induction p with
  | stay x =>
    exact ⟨x,.refl x (of_decide_eq_true ok) le_rfl⟩
  | ordinary x =>
    exact ⟨max x (shortcutStep x),.ordinary x (of_decide_eq_true ok)
      (Nat.le_max_left ..) (Nat.le_max_right ..)⟩
  | earlier c =>
    obtain ⟨hp,hs⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨pos,lt⟩ := of_decide_eq_true hp
    exact ⟨max c (upper c),.earlier c hs pos lt (Nat.le_max_left ..) (Nat.le_max_right ..)⟩
  | wallet y =>
    obtain ⟨pos,fee⟩ := of_decide_eq_true ok
    exact ⟨max 1 y,.wallet y pos fee (Nat.le_max_left ..) (Nat.le_max_right ..)⟩
  | reverse p ih => exact (ih ok).symm
  | append p q ih jh =>
    obtain ⟨pq,eq⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨pv,qv⟩ := Bool.and_eq_true_iff.mp pq
    have mid : p.ends.2 = q.ends.1 := of_decide_eq_true eq
    exact (ih pv).trans (mid.symm ▸ jh qv)

theorem Path.certificate {B M x y : ℕ} (h : Path B M x y) :
    ∃ p : Certificate, p.valid B = true ∧ p.ends = (x,y) := by
  induction h with
  | refl x pos _ => exact ⟨.stay x, decide_eq_true pos, rfl⟩
  | ordinary x pos _ _ => exact ⟨.ordinary x, decide_eq_true pos, rfl⟩
  | earlier c sc pos cheap _ _ =>
    exact ⟨.earlier c, Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨pos,cheap⟩,sc⟩, rfl⟩
  | wallet y pos fee _ _ => exact ⟨.wallet y,decide_eq_true ⟨pos,fee⟩,rfl⟩
  | symm _ ih =>
    obtain ⟨p,pv,pe⟩ := ih
    exact ⟨.reverse p,pv,by simp [Certificate.ends,pe]⟩
  | trans _ _ ih jh =>
    obtain ⟨p,pv,pe⟩ := ih
    obtain ⟨q,qv,qe⟩ := jh
    exact ⟨.append p q,by simp [Certificate.valid,pv,qv,pe,qe],
      by simp [Certificate.ends,pe,qe]⟩

/-- Replaying a finite submitted certificate is sound and complete for the
universal local implication. There is no assertion that a certificate exists
for an arbitrary sparse B. -/
theorem callback_iff_checked_certificate {B : ℕ} (pos : 0 < B) (sB : TriplingMersenneSupport.S B) :
    (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      TriplingAgreementBelowWith V P B → Q P B) ↔
      ∃ p : Certificate, p.valid B = true ∧ p.ends = (B,upper B) := by
  rw [callback_iff_finite_path pos sB]
  constructor
  · rintro ⟨M,h⟩
    exact h.certificate
  · rintro ⟨p,ok,ends⟩
    have h := p.sound B ok
    rwa [ends] at h

#print axioms callback_iff_checked_certificate
#print axioms component_below
#print axioms callback_iff_finite_path
#print axioms collatz_iff_finite_paths
end CollatzConjecture.OriginalFinitePathCompleteness

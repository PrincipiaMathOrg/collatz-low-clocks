import Collatz.Community.Ledger.TriplingChargedClassRank

/-! Paying a gate at the full charged price 152 cannot enlarge the collection
of finite 38-interval covers. A forward charged gate can be truncated before
the gate; a reverse charged gate can be replaced by two ordinary I steps.
All wallets refer to the same original parent. -/
namespace CollatzConjecture.TriplingChargedGateElimination
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingLowClockTree (NCover)
open private stepForm follow finish small from Collatz.Community.Ledger.TriplingTowerForkRoute

set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- The original free gate, or a gate bought at its full charged price. -/
def fullPay (bl : List (ℕ × ℕ)) (A S : ℕ) (x : Form) : Bool :=
  pay bl A S x || small A S 152 x

private theorem step_mono {old new : Form → Bool}
    (h : ∀ x, old x=true → new x=true) {x y : Form} {op : ℕ}
    (ok : stepForm old x op=some y) : stepForm new x op=some y := by
  rcases op with _|_|_|_|_|_|op
  · exact ok
  · exact ok
  · exact ok
  · exact ok
  · simp only [stepForm] at ok ⊢
    split at ok
    · rename_i c
      rw [if_pos ⟨c.1,c.2.1,h _ c.2.2⟩]
      exact ok
    · contradiction
  · simp only [stepForm] at ok ⊢
    split at ok
    · rename_i c
      rw [if_pos ⟨c.1,c.2.1,h _ c.2.2⟩]
      exact ok
    · contradiction
  · simp [stepForm] at ok

private theorem full_mono (bl : List (ℕ × ℕ)) (A S : ℕ) (x : Form)
    (h : pay bl A S x=true) : fullPay bl A S x=true := by
  simp [fullPay,h]

/-- Two ordinary inverse-odd steps replace an affordable reverse charged gate. -/
theorem reverse_truncation (fee : Form → Bool) (a s A S : ℕ)
    (ha : a%81=8) (hs : s%81=0)
    (paid : small A S 152 ((a+1)/9,s/9)=true) :
    finish A S 38 (follow fee (a,s) [3,3])=true := by
  have h1 : a%3=2 ∧ s%3=0 := by omega
  have h2 : ((2*a-1)/3)%3=2 ∧ (2*s/3)%3=0 := by omega
  have ea : (2*((2*a-1)/3)-1)/3=4*((a+1)/9)-1 := by omega
  have es : 2*(2*s/3)/3=4*(s/9) := by omega
  have cp : 0<(a+1)/9 := by omega
  simp only [small,decide_eq_true_eq] at paid
  simp only [follow,stepForm,h1,if_pos,true_and,Option.bind_some,
    h2,ea,es,finish,Bool.and_eq_true,decide_eq_true_eq,small]
  constructor
  · omega
  · constructor <;> omega

private theorem blocked_step {bl : List (ℕ × ℕ)} {A S : ℕ} {x y : Form} {op : ℕ}
    (blocked : stepForm (pay bl A S) x op=none)
    (ok : stepForm (fullPay bl A S) x op=some y) :
    ∃ w, finish A S 38 (follow (pay bl A S) x w)=true := by
  obtain ⟨a,s⟩ := x
  rcases op with _|_|_|_|_|_|op
  · simp [stepForm] at blocked
  · rw [show stepForm (fullPay bl A S) (a,s) 1=stepForm (pay bl A S) (a,s) 1 from rfl,blocked] at ok
    contradiction
  · rw [show stepForm (fullPay bl A S) (a,s) 2=stepForm (pay bl A S) (a,s) 2 from rfl,blocked] at ok
    contradiction
  · rw [show stepForm (fullPay bl A S) (a,s) 3=stepForm (pay bl A S) (a,s) 3 from rfl,blocked] at ok
    contradiction
  · simp only [stepForm] at ok blocked
    split at ok
    · rename_i c
      have no : pay bl A S (a,s)≠true := by
        intro h
        rw [if_pos ⟨c.1,c.2.1,h⟩] at blocked
        contradiction
      have paid : small A S 152 (a,s)=true := by
        have h := Bool.or_eq_true_iff.mp c.2.2
        exact h.resolve_left no
      refine ⟨[],?_⟩
      simp only [small,decide_eq_true_eq] at paid
      simp only [follow,finish,Bool.and_eq_true,decide_eq_true_eq,small]
      exact ⟨by omega,by constructor <;> omega⟩
    · contradiction
  · simp only [stepForm] at ok blocked
    split at ok
    · rename_i c
      have no : pay bl A S ((a+1)/9,s/9)≠true := by
        intro h
        rw [if_pos ⟨c.1,c.2.1,h⟩] at blocked
        contradiction
      have paid : small A S 152 ((a+1)/9,s/9)=true :=
        (Bool.or_eq_true_iff.mp c.2.2).resolve_left no
      exact ⟨[3,3],reverse_truncation _ _ _ _ _ c.1 c.2.1 paid⟩
    · contradiction
  · simp [stepForm] at ok

private theorem walk_eliminate {bl : List (ℕ × ℕ)} {A S : ℕ}
    (w : List ℕ) {x y : Form}
    (ok : follow (fullPay bl A S) x w=some y) :
    (∃ v, follow (pay bl A S) x v=some y) ∨
    (∃ v, finish A S 38 (follow (pay bl A S) x v)=true) := by
  induction w generalizing x with
  | nil => exact Or.inl ⟨[],ok⟩
  | cons op rest ih =>
    cases old : stepForm (pay bl A S) x op with
    | none =>
      cases extra : stepForm (fullPay bl A S) x op with
      | none => simp [follow,extra] at ok
      | some z => exact Or.inr (blocked_step old extra)
    | some z =>
      have extra := step_mono (full_mono bl A S) old
      have tail : follow (fullPay bl A S) z rest=some y := by
        simpa only [follow,extra,Option.bind_some] using ok
      rcases ih tail with ⟨v,hv⟩|⟨v,hv⟩
      · exact Or.inl ⟨op::v,by simpa only [follow,old,Option.bind_some] using hv⟩
      · exact Or.inr ⟨op::v,by simpa only [follow,old,Option.bind_some] using hv⟩

theorem word_eliminate {bl : List (ℕ × ℕ)} {A S : ℕ} {w : List ℕ} {x : Form}
    (ok : finish A S 38 (follow (fullPay bl A S) x w)=true) :
    ∃ v, finish A S 38 (follow (pay bl A S) x v)=true := by
  cases eqn : follow (fullPay bl A S) x w with
  | none => simp [eqn,finish] at ok
  | some y =>
    rcases walk_eliminate w eqn with ⟨v,hv⟩|h
    · exact ⟨v,by simpa only [eqn,hv] using ok⟩
    · exact h

def fullPlain (bl : List (ℕ × ℕ)) (a s : ℕ) (w : List ℕ) : Bool :=
  finish (38*a) (38*s) 38 (follow (fullPay bl (38*a) (38*s)) (a,s) w)

def fullFork (bl : List (ℕ × ℕ)) (a s : ℕ) (p l r : List ℕ) : Bool :=
  let fee := fullPay bl (38*a) (38*s)
  let doneWord := fun x w => finish (38*a) (38*s) 38 (follow fee x w)
  match follow fee (a,s) p with
  | none => false
  | some x => decide (x.1%2=1 ∧ x.2%2=0) &&
      doneWord ((x.1-1)/2,x.2/2) l && doneWord (2*x.1+1,2*x.2) r

def fullSafe (bl : List (ℕ × ℕ)) : NCover → ℕ → ℕ → Bool
  | .word w,a,s => fullPlain bl a s w
  | .fork p l r,a,s => fullFork bl a s p l r
  | .two l r,a,s => fullSafe bl l a (2*s) && fullSafe bl r (a+s) (2*s)
  | .three l m r,a,s => fullSafe bl l a (3*s) && fullSafe bl m (a+s) (3*s) &&
      fullSafe bl r (a+2*s) (3*s)

/-- Any finite full-price cover has a cover using only free comparisons.
The original 38 wallet and descent target are preserved at every leaf. -/
theorem cover_eliminate {bl : List (ℕ × ℕ)} (t : NCover) (a s : ℕ)
    (ok : fullSafe bl t a s=true) :
    ∃ v : NCover, gSafe bl 38 38 v a s=true := by
  induction t generalizing a s with
  | word w =>
    obtain ⟨v,hv⟩ := word_eliminate ok
    exact ⟨.word v,hv⟩
  | fork p l r =>
    simp only [fullSafe,fullFork] at ok
    cases pre : follow (fullPay bl (38*a) (38*s)) (a,s) p with
    | none => simp [pre] at ok
    | some x =>
      simp only [pre,Bool.and_eq_true,decide_eq_true_eq] at ok
      rcases walk_eliminate p pre with ⟨v,hv⟩|⟨v,hv⟩
      · obtain ⟨l',hl⟩ := word_eliminate ok.1.2
        obtain ⟨r',hr⟩ := word_eliminate ok.2
        refine ⟨.fork v l' r',?_⟩
        change
          (match follow (pay bl (38*a) (38*s)) (a,s) v with
          | none => false
          | some z => decide (z.1%2=1 ∧ z.2%2=0) &&
              finish (38*a) (38*s) 38
                (follow (pay bl (38*a) (38*s)) ((z.1-1)/2,z.2/2) l') &&
              finish (38*a) (38*s) 38
                (follow (pay bl (38*a) (38*s)) (2*z.1+1,2*z.2) r'))=true
        rw [hv]
        simp only [Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨⟨ok.1.1,hl⟩,hr⟩
      · exact ⟨.word v,hv⟩
  | two l r il ir =>
    obtain ⟨v,hv⟩ := il a (2*s) (Bool.and_eq_true_iff.mp ok).1
    obtain ⟨w,hw⟩ := ir (a+s) (2*s) (Bool.and_eq_true_iff.mp ok).2
    exact ⟨.two v w,Bool.and_eq_true_iff.mpr ⟨hv,hw⟩⟩
  | three l m r il im ir =>
    obtain ⟨v,hv⟩ := il a (3*s) (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    obtain ⟨w,hw⟩ := im (a+s) (3*s) (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    obtain ⟨z,hz⟩ := ir (a+2*s) (3*s) (Bool.and_eq_true_iff.mp ok).2
    exact ⟨.three v w z,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hv,hw⟩,hz⟩⟩

theorem interval_cover_eliminate {bl : List (ℕ × ℕ)}
    (h : ∃ t, fullSafe bl t 2 1=true) :
    ∃ t, gSafe bl 38 38 t 2 1=true := by
  obtain ⟨t,ht⟩ := h
  exact cover_eliminate t 2 1 ht

#print axioms cover_eliminate
#print axioms interval_cover_eliminate
end CollatzConjecture.TriplingChargedGateElimination

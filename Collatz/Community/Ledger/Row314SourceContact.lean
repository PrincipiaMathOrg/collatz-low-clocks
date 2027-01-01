import Collatz.Community.Ledger.OneFamilySourceDescentBypass
import Collatz.Community.Ledger.Row314CriticalTransfer

/-! Use the local case split of OneFamilySourceDescentBypass.restricted_owner
at one specified caller. All smaller premises and all requests are local. -/
namespace CollatzConjecture.Row314SourceContact
open OneFamilySourceDescentBypass (Support RawDescent)
open OneFamilyVisitorRowSourceBypass
open OneFamilyRetainedSource OneFamilyReduction
open TriplingOneFamilySparseRequests (parent source Q)
open TriplingMersenneSupport (paperRequests)
open Row314CriticalTransfer (Inv)
open private offset_constant from Collatz.Community.Ledger.OneFamilyOwnerReturnSourceBypass
open private paidPhase owner_label from Collatz.Community.Ledger.OneFamilyTernaryOwnerSourceBypass
open private phase_label from Collatz.Community.Ledger.OneFamilyVisitorRowSourceBypass

set_option maxHeartbeats 10000000
set_option maxRecDepth 40000

def Eligible (n : ℕ) : Prop :=
    1 < n ∧ n%4=3 ∧
    OneFamilyRetainedSource.live n ∧
    OneFamilyRetainedSource.Keep n ∧
    (¬ ∃ j : ℕ, n =
      1079428281107955455 + 2^60*j) ∧
    (¬ ∃ m : ℕ, (SparseOwnerReturns.Covered m ∨
      m%59049=5238 ∨ m%59049=13769 ∨ m%59049=33452 ∨ m%59049=44604) ∧
      n = SparseOwnerReturns.source m) ∧
    (¬ ∃ j : ℕ, OneFamilyRetainedSource.live
      (6867465800156068235158248431+7631697331525521036810387456*j) ∧
      n = SparseOwnerReturns.source (53135+59049*j)) ∧
    (¬ ∃ r : ℕ, n = SparseOwnerReturns.source (53135+59049*(1208+2187*r))) ∧
    (¬ ∃ a s k : ℕ, (a,s)∈phases ∧
      n=SparseOwnerReturns.source (53135+59049*(a+s*k))) ∧
    ¬ RawDescent n

def Contact (n c : ℕ) : Prop :=
  Eligible n ∧ ¬ForwardPaid c ∧ ∃ q ∈ paperRequests, ∃ t, source q t=n ∧ parent q t=c

variable {P : ℕ → Prop} {n c : ℕ}

theorem data (h : Contact n c) :
    0<c ∧ c%144=10 ∧ c<196609*n ∧ Support c ∧ ¬ForwardPaid c := by
  obtain ⟨⟨_,_,a,b,d,e,f,g,i,j⟩,np,q,hq,t,rfl,rfl⟩ := h
  obtain ⟨s,k⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds q hq
  obtain ⟨pos,row,bound⟩ := k t
  exact ⟨pos,row,bound,⟨q,hq,t,s,rfl,row,a,b,d,e,f,g,i,j⟩,np⟩

theorem step (hp : Inv P) (pn : 0<n) (kn : Keep n)
    (IH : ∀ y, y < n → 0<y → Keep y → (P y ↔ P 1))
    (gates : ∀ c, Contact n c → Q P c) : P n ↔ P 1 := by
  have L := laws_of_invariant hp
  have unitIH : ∀ m, 0 < m → m < n → m % 3 ≠ 0 → (P m ↔ P 1) :=
    fun m pm lt um => IH m lt pm (Or.inr (Or.inl um))
  by_cases desc : RawDescent n
  · obtain ⟨w,i,j,pw,lt,kw,meeting⟩ := desc
    have hN := OneFamilyChainEndToEnd.label_iterate hp i n
    have hW := OneFamilyChainEndToEnd.label_iterate hp j w
    rw [meeting] at hN
    exact hN.trans (hW.symm.trans (IH w lt pw kw))
  by_cases owner : ∃ m : ℕ, paidPhase m ∧ n=SparseOwnerReturns.source m
  · exact owner_label hp n unitIH owner
  by_cases visitor : ∃ j : ℕ,
      OneFamilyRetainedSource.live (6867465800156068235158248431+7631697331525521036810387456*j) ∧
      n = SparseOwnerReturns.source (53135+59049*j)
  · obtain ⟨j, alive, rfl⟩ := visitor
    exact OneFamilyRowThreeRetainedVisitor.source_label hp j alive (fun y py lt ky => IH y lt py ky)
  by_cases doubleHit : ∃ r : ℕ, n = SparseOwnerReturns.source (53135+59049*(1208+2187*r))
  · obtain ⟨r, rfl⟩ := doubleHit
    exact OneFamilyDoubleVisitorReturn.source_label hp r (fun y py lt ky => IH y lt py ky)
  by_cases rowHit : ∃ a s k : ℕ, (a,s)∈phases ∧ n=SparseOwnerReturns.source (53135+59049*(a+s*k))
  · obtain ⟨a,s,k,phase,rfl⟩ := rowHit
    exact phase_label hp phase k (fun y py lt ky => IH y lt py ky)
  by_cases offset : ∃j : ℕ,n=1079428281107955455+2^60*j
  · exact offset_constant hp n unitIH offset
  -- An odd y with T y < n steps to a smaller unit.
  have deleted : ∀ y, 0 < y → y % 2 = 1 → 3 * y + 1 < 2 * n → (P y ↔ P 1) := by
    intro y py oy lt
    have e := hp y
    rw [step_odd oy] at e
    exact e.trans (unitIH _ (by omega) (by omega) (by omega))
  rcases Nat.lt_or_ge n 2 with small | big
  · have one : n = 1 := by omega
    subst one
    exact Iff.rfl
  by_cases ev : n % 2 = 0
  · have e1 : P n ↔ P (n/2) := by
      have := L.even (n/2)
      rwa [show 2*(n/2) = n by omega] at this
    by_cases km : Keep (n/2)
    · exact e1.trans (IH (n/2) (by omega) (by omega) km)
    · have o : (n/2) % 2 = 1 := by
        by_contra h
        exact km (Or.inl (by omega))
      have t3 : (n/2) % 3 = 0 := by
        by_contra h
        exact km (Or.inr (Or.inl h))
      exact e1.trans (deleted _ (by omega) o (by omega))
  by_cases m4 : n % 4 = 1
  · have e : P n ↔ P (3*(n/4)+1) := by
      have h1 := L.odd (2*(n/4))
      have h2 := L.even (3*(n/4)+1)
      rw [show 2*(2*(n/4))+1 = n by omega, show 3*(2*(n/4))+2 = 2*(3*(n/4)+1) by ring] at h1
      exact h1.trans h2
    exact e.trans (unitIH _ (by omega) (by omega) (by omega))
  have m3 : n % 4 = 3 := by omega
  have odd : n % 2 = 1 := by omega
  by_cases lv : live n
  · obtain ⟨e, he, j', hx, base, b, d, ht, pb, bs, ds, sound⟩ := hard_cover n m3
    cases j' with
    | zero =>
      -- The base point has an ordinary drop.
      have hb : TriplingOneFamilySparseRequests.drops n 178 n = true := by
        have h0 := base
        unfold OneFamilySparseBaseStandalone.baseOK OneFamilySparseBaseStandalone.baseFuel at h0
        rw [base_drops_eq] at h0
        rwa [show 4*e.2.1+3 = n by omega] at h0
      obtain ⟨y, py, lt, uy, lab⟩ := odd_drop hp odd hb
      exact lab.trans (unitIH y py lt uy)
    | succ t =>
      have xn : start e + stride e * t = n := by
        unfold start stride
        rw [hx]
        ring
      have calls : CallsPaper P (start e + stride e * t) := by
        rw [xn]
        unfold CallsPaper
        intro q hq t' hs
        obtain ⟨spos, hb⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds q hq
        obtain ⟨ppos, prof, plt⟩ := hb t'
        rw [hs] at plt
        by_cases paid : ForwardPaid (TriplingOneFamilySparseRequests.parent q t')
        · -- both arms pay forward at the original price; the terminals are units below `n`
          obtain ⟨i, k, pu, ku, pv, kv⟩ := paid
          have c3 : TriplingOneFamilySparseRequests.parent q t' % 3 = 1 := by omega
          have hu := unitIH _ pu (by omega) (iterate_unit (by omega) i)
          have hv := unitIH _ pv (by omega) (iterate_unit (by omega) k)
          have lu := OneFamilyChainEndToEnd.label_iterate hp i (TriplingOneFamilySparseRequests.parent q t')
          have lw := OneFamilyChainEndToEnd.label_iterate hp k
            (9 * TriplingOneFamilySparseRequests.parent q t' - 1)
          exact (lu.trans hu).trans (lw.trans hv).symm
        · exact gates _ ⟨⟨by omega,m3,lv,kn,offset,owner,visitor,doubleHit,rowHit,desc⟩,
            paid,q,hq,t',hs,rfl⟩
      have lab := sound P L t calls
      rw [xn] at lab
      have yn : b + d * t < n := by
        rw [← xn]
        have := Nat.mul_le_mul_right t ds
        omega
      by_cases ky : Keep (b + d * t)
      · exact lab.trans (IH _ yn (by omega) ky)
      · have oy : (b + d * t) % 2 = 1 := by
          by_contra h
          exact ky (Or.inl (by omega))
        have big2 : ¬ (2 * (start e + stride e * t) ≤ 3 * (b + d * t) + 1) := fun hle =>
          ky (Or.inr (Or.inr ⟨e, he, b, d, ht, t, rfl, by rw [xn]; exact lv, hle⟩))
        rw [xn] at big2
        exact lab.trans (deleted _ (by omega) oy (by omega))
  · -- A smaller unit occurs within the bit length.
    have hd : TriplingOneFamilySparseRequests.drops n (Nat.size n) n = true := by
      unfold live at lv
      simpa using lv
    obtain ⟨y, py, lt, uy, lab⟩ := odd_drop hp odd hd
    exact lab.trans (unitIH y py lt uy)

structure Minimum (P : ℕ → Prop) (n : ℕ) : Prop where
  positive : 0<n
  kept : Keep n
  differs : ¬(P n ↔ P 1)
  prior : ∀ y, y < n → 0<y → Keep y → (P y ↔ P 1)

theorem Minimum.request (h : Minimum P n) (inv : Inv P) :
    ∃ c, Contact n c ∧ ¬Q P c := by
  by_contra no
  apply h.differs
  apply step inv h.positive h.kept h.prior
  intro c h
  by_contra fail
  exact no ⟨c,h,fail⟩

theorem minimum (bad : ¬(P c ↔ P 1)) (pos : 0<c) (kc : Keep c) :
    ∃ n, n≤c ∧ Minimum P n := by
  classical
  have ex : ∃ z, 0<z ∧ Keep z ∧ ¬(P z ↔ P 1) := ⟨c,pos,kc,bad⟩
  obtain ⟨p,k,nh⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,Nat.find_min' ex ⟨pos,kc,bad⟩,p,k,nh,?_⟩
  intro y lt py ky
  by_contra fail
  exact Nat.find_min ex lt ⟨py,ky,fail⟩

theorem two_arms (bad : ¬Q P c) (cp : 0<c) (prof : c%9=1) :
    ∃ n, n≤9*c-1 ∧ Minimum P n := by
  by_cases low : P c ↔ P 1
  · exact minimum (c:=9*c-1) (fun eq => bad (low.trans eq.symm)) (by omega)
      (.inr (.inl (by omega)))
  obtain ⟨n,le,h⟩ := minimum low cp (.inr (.inl (by omega)))
  exact ⟨n,by omega,h⟩

#print axioms data
#print axioms step
#print axioms Minimum.request
#print axioms minimum
#print axioms two_arms
end CollatzConjecture.Row314SourceContact

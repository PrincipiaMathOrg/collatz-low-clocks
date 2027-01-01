import Collatz.Community.Ledger.OneFamilyTernaryOwnerSourceBypass
import Collatz.Community.Ledger.OneFamilyRowThreeRetainedVisitor

namespace CollatzConjecture.OneFamilyRowThreeSourceBypass
open OneFamilyRetainedSource OneFamilyReduction
open private offset_constant from Collatz.Community.Ledger.OneFamilyOwnerReturnSourceBypass
open private paidPhase owner_label from Collatz.Community.Ledger.OneFamilyTernaryOwnerSourceBypass
set_option maxHeartbeats 400000

def SStarAvoidRowThree (c : ℕ) : Prop :=
  ∃ q ∈ TriplingMersenneSupport.paperRequests, ∃ t : ℕ,
    0 < q.parentStride ∧
    TriplingOneFamilySparseRequests.parent q t = c ∧ c % 144 = 10 ∧
    OneFamilyRetainedSource.live (TriplingOneFamilySparseRequests.source q t) ∧
    OneFamilyRetainedSource.Keep (TriplingOneFamilySparseRequests.source q t) ∧
    (¬ ∃ j : ℕ, TriplingOneFamilySparseRequests.source q t =
      1079428281107955455 + 2^60*j) ∧
    (¬ ∃ m : ℕ, (SparseOwnerReturns.Covered m ∨
      m%59049=5238 ∨ m%59049=13769 ∨ m%59049=33452 ∨ m%59049=44604) ∧
      TriplingOneFamilySparseRequests.source q t = SparseOwnerReturns.source m) ∧
    ¬ ∃ j : ℕ, OneFamilyRetainedSource.live
      (6867465800156068235158248431+7631697331525521036810387456*j) ∧
      TriplingOneFamilySparseRequests.source q t = SparseOwnerReturns.source (53135+59049*j)

private theorem restricted_owner {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (gates : ∀ c, SStarAvoidRowThree c → ¬ ForwardPaid c → TriplingOneFamilySparseRequests.Q P c) :
    ∀ n, 0 < n → Keep n → (P n ↔ P 1) := by
  have L := laws_of_invariant hp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro pn kn
  have unitIH : ∀ m, 0 < m → m < n → m % 3 ≠ 0 → (P m ↔ P 1) :=
    fun m pm lt um => IH m lt pm (Or.inr (Or.inl um))
  by_cases owner : ∃ m : ℕ, paidPhase m ∧ n=SparseOwnerReturns.source m
  · exact owner_label hp n unitIH owner
  by_cases visitor : ∃ j : ℕ,
      OneFamilyRetainedSource.live (6867465800156068235158248431+7631697331525521036810387456*j) ∧
      n = SparseOwnerReturns.source (53135+59049*j)
  · obtain ⟨j, alive, rfl⟩ := visitor
    exact OneFamilyRowThreeRetainedVisitor.source_label hp j alive (fun y py lt ky => IH y lt py ky)
  by_cases offset : ∃j : ℕ,n=1079428281107955455+2^60*j
  · exact offset_constant hp n unitIH offset
  -- an odd `y` with `T y < n`: its step is a smaller unit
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
      -- a base point: the landed ordinary drop of the leaf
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
        · exact gates _ ⟨q, hq, t', spos, rfl, prof, by rw [hs]; exact lv, by rw [hs]; exact kn, by rw [hs]; exact offset, by rw [hs]; exact owner, by rw [hs]; exact visitor⟩ paid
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
  · -- not live: a smaller unit within the bit length
    have hd : TriplingOneFamilySparseRequests.drops n (Nat.size n) n = true := by
      unfold live at lv
      simpa using lv
    obtain ⟨y, py, lt, uy, lab⟩ := odd_drop hp odd hd
    exact lab.trans (unitIH y py lt uy)

private theorem constant_of_owner_unpaid {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (gates : ∀ c, SStarAvoidRowThree c → ¬ ForwardPaid c → TriplingOneFamilySparseRequests.Q P c)
    (n : ℕ) (pn : 0 < n) : P n ↔ P 1 := by
  by_cases kn : Keep n
  · exact restricted_owner hp gates n pn kn
  · have o : n % 2 = 1 := by
      by_contra h
      exact kn (Or.inl (by omega))
    have e := hp n
    rw [step_odd o] at e
    exact e.trans (restricted_owner hp gates _ (by omega) (Or.inr (Or.inl (by omega))))

theorem constant_iff_row_three_unpaid {P : ℕ → Prop}
    (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → (P n ↔ P 1)) ↔
      ∀ c : ℕ, SStarAvoidRowThree c → ¬ OneFamilyRetainedSource.ForwardPaid c →
        TriplingOneFamilySparseRequests.Q P c
 := by
  constructor
  · intro all c hc _
    obtain ⟨q,hq,t,stride,eqn,prof,lv,keep,avoid,owner,visitor⟩ := hc
    exact (all c (by omega)).trans (all (9*c-1) (by omega)).symm
  · intro gates n positive
    exact constant_of_owner_unpaid hp gates n positive

open TriplingOneFamilySparseRequests
open private A S q0 q254 q11400 all_requests from
  Collatz.Community.Ledger.OneFamilyOffsetPhaseFourParentOmission
open private predecessor_contact0 predecessor_contact254 predecessor_contact11400 from
  Collatz.Community.Ledger.OneFamilyOwnerReturnSourceBypass
open private miss_sound from Collatz.Community.Ledger.OneFamilyScaledOffsetParentOmission

/-- A live row-3 visitor excludes every request for the corresponding owner parent. -/
theorem owner_parent_omitted (j : ℕ)
    (alive : OneFamilyRetainedSource.live (6867465800156068235158248431+7631697331525521036810387456*j)) :
    ¬ SStarAvoidRowThree (203230772397701402472874 + 229766158998662761414656*(53135+59049*j)) := by
  let m := 53135+59049*j
  intro requested
  obtain ⟨q,mem,t,_,contact,_,live,_,offset,_,visitor⟩ := requested
  have contact' : parent q t = A + S*m := contact
  rcases all_requests q mem with h | h | h | h
  · subst q
    have drop := predecessor_contact0 t m contact'
    unfold OneFamilyRetainedSource.live at live
    rw [drop] at live
    contradiction
  · subst q
    exact visitor ⟨j,alive,predecessor_contact254 t m contact'⟩
  · subst q
    exact offset ⟨214+243*m,predecessor_contact11400 t m contact'⟩
  · exact miss_sound A S q h t m contact'

open TriplingOneFamilySparseRequests
open private retainedRequest request_member from Collatz.Community.Ledger.OneFamilyCofinalRetainedSource

private theorem cofinal_previous_support (L : ℕ) : ∃ j : ℕ, L < j ∧
    let m := 53135+59049*j
    OneFamilyRetainedSource.live (6867465800156068235158248431+7631697331525521036810387456*j) ∧
    OneFamilyTernaryOwnerSourceBypass.SStarAvoidTernaryReturns
      (203230772397701402472874+229766158998662761414656*m) := by
  obtain ⟨j,t,large,_,_,rowLive,alive,kept,binary,ternary⟩ :=
    OneFamilyRowThreeRetainedVisitor.cofinal_guard L
  let m := 53135+59049*j
  let k := 459415627707477489+519400496868360192*m
  have src : source retainedRequest k=SparseOwnerReturns.source m := by
    dsimp [source,retainedRequest,k,SparseOwnerReturns.source]
    ring
  have par : parent retainedRequest k=203230772397701402472874+229766158998662761414656*m := by
    dsimp [parent,retainedRequest,k]
    ring
  have allowed : ¬(SparseOwnerReturns.Covered m ∨ m%59049=5238 ∨ m%59049=13769 ∨
      m%59049=33452 ∨ m%59049=44604) := by
    change m%59049=53135 at ternary
    rintro (hit|hit|hit|hit|hit)
    · exact binary hit
    all_goals omega
  refine ⟨j,large,rowLive,retainedRequest,request_member,k,by decide,par,by omega,
    src ▸ alive,src ▸ kept,?_,?_⟩
  · rintro ⟨i,eq⟩
    rw [src] at eq
    unfold SparseOwnerReturns.source at eq
    omega
  · rintro ⟨i,hit,eq⟩
    rw [src] at eq
    unfold SparseOwnerReturns.source at eq
    have same : i=m := by omega
    exact allowed (same ▸ hit)

/-- The new support is contained in the previous one, with cofinally many owner
    parents in the difference. Both supports are evaluated before ForwardPaid. -/
theorem cofinal_proper_subsupport :
    (∀ c : ℕ, SStarAvoidRowThree c →
      OneFamilyTernaryOwnerSourceBypass.SStarAvoidTernaryReturns c) ∧
    (∀ L : ℕ, ∃ j : ℕ, L < j ∧
      let b := 203230772397701402472874 + 229766158998662761414656*(53135+59049*j)
      OneFamilyTernaryOwnerSourceBypass.SStarAvoidTernaryReturns b ∧ ¬SStarAvoidRowThree b) := by
  constructor
  · intro c current
    obtain ⟨q,mem,t,stride,contact,residue,alive,keep,offset,owner,_⟩ := current
    exact ⟨q,mem,t,stride,contact,residue,alive,keep,offset,owner⟩
  · intro L
    obtain ⟨j,large,live,old⟩ := cofinal_previous_support L
    exact ⟨j,large,old,owner_parent_omitted j live⟩

end CollatzConjecture.OneFamilyRowThreeSourceBypass
#print axioms CollatzConjecture.OneFamilyRowThreeSourceBypass.cofinal_proper_subsupport
#print axioms CollatzConjecture.OneFamilyRowThreeSourceBypass.SStarAvoidRowThree
#print axioms CollatzConjecture.OneFamilyRowThreeSourceBypass.constant_iff_row_three_unpaid
#print axioms CollatzConjecture.OneFamilyRowThreeSourceBypass.owner_parent_omitted

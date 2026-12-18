import Collatz.Community.Ledger.OneFamilySourceDescentBypass

namespace CollatzConjecture.OneFamilySourceArmPayment
open OneFamilyVisitorRowSourceBypass
open OneFamilySourceDescentBypass (RawDescent)
open OneFamilyRetainedSource OneFamilyReduction
open private offset_constant from Collatz.Community.Ledger.OneFamilyOwnerReturnSourceBypass
open private paidPhase owner_label from Collatz.Community.Ledger.OneFamilyTernaryOwnerSourceBypass
set_option maxHeartbeats 400000
open private phase_label from Collatz.Community.Ledger.OneFamilyVisitorRowSourceBypass

/-- Both parent endpoints meet retained positive donors strictly below this source. -/
def ArmPaid (n B : ℕ) : Prop :=
  (∃ w : ℕ, (0<w ∧ w<n ∧ Keep w) ∧ ∃ i j : ℕ, shortcutStep^[i] B=shortcutStep^[j] w) ∧
    (∃ w : ℕ, (0<w ∧ w<n ∧ Keep w) ∧ ∃ i j : ℕ, shortcutStep^[i] (9*B-1)=shortcutStep^[j] w)

private theorem compare_of_arms {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n B : ℕ} (IH : ∀ w, w<n → 0<w → Keep w → (P w ↔ P 1))
    (paid : ArmPaid n B) : TriplingOneFamilySparseRequests.Q P B := by
  have label (x : ℕ)
      (donor : ∃ w : ℕ, (0<w ∧ w<n ∧ Keep w) ∧
        ∃ i j : ℕ, shortcutStep^[i] x=shortcutStep^[j] w) : P x ↔ P 1 := by
    obtain ⟨w,⟨pw,lt,kw⟩,i,j,meeting⟩ := donor
    have first := OneFamilyChainEndToEnd.label_iterate hp i x
    have second := OneFamilyChainEndToEnd.label_iterate hp j w
    rw [meeting] at first
    exact first.trans (second.symm.trans (IH w lt pw kw))
  exact (label B paid.1).trans (label (9*B-1) paid.2).symm

def Support (c : ℕ) : Prop :=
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
    (¬ ∃ j : ℕ, OneFamilyRetainedSource.live
      (6867465800156068235158248431+7631697331525521036810387456*j) ∧
      TriplingOneFamilySparseRequests.source q t = SparseOwnerReturns.source (53135+59049*j)) ∧
    (¬ ∃ r : ℕ, TriplingOneFamilySparseRequests.source q t = SparseOwnerReturns.source (53135+59049*(1208+2187*r))) ∧
    (¬ ∃ a s k : ℕ, (a,s)∈phases ∧
      TriplingOneFamilySparseRequests.source q t=SparseOwnerReturns.source (53135+59049*(a+s*k))) ∧
    ¬ RawDescent (TriplingOneFamilySparseRequests.source q t) ∧
    ¬ ArmPaid (TriplingOneFamilySparseRequests.source q t) c

/-- Forget just the arm-payment test, keeping the same original request and parameter. -/
theorem subsupport (c : ℕ) (hc : Support c) : OneFamilySourceDescentBypass.Support c := by
  obtain ⟨q,hq,t,hs,he,hr,alive,kept,off,owner,visitor,doubleHit,rows,minimal,_⟩ := hc
  exact ⟨q,hq,t,hs,he,hr,alive,kept,off,owner,visitor,doubleHit,rows,minimal⟩

private theorem restricted_owner {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (gates : ∀ c, Support c → ¬ ForwardPaid c → TriplingOneFamilySparseRequests.Q P c) :
    ∀ n, 0 < n → Keep n → (P n ↔ P 1) := by
  have L := laws_of_invariant hp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro pn kn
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
        · by_cases arms : ArmPaid n (TriplingOneFamilySparseRequests.parent q t')
          · exact compare_of_arms hp IH arms
          · exact gates _ ⟨q, hq, t', spos, rfl, prof, by rw [hs]; exact lv, by rw [hs]; exact kn, by rw [hs]; exact offset, by rw [hs]; exact owner, by rw [hs]; exact visitor, by rw [hs]; exact doubleHit, by rw [hs]; exact rowHit, by rw [hs]; exact desc, by rw [hs]; exact arms⟩ paid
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
    (gates : ∀ c, Support c → ¬ ForwardPaid c → TriplingOneFamilySparseRequests.Q P c)
    (n : ℕ) (pn : 0 < n) : P n ↔ P 1 := by
  by_cases kn : Keep n
  · exact restricted_owner hp gates n pn kn
  · have o : n % 2 = 1 := by
      by_contra h
      exact kn (Or.inl (by omega))
    have e := hp n
    rw [step_odd o] at e
    exact e.trans (restricted_owner hp gates _ (by omega) (Or.inr (Or.inl (by omega))))


theorem constant_iff_arm_payment {P : ℕ → Prop}
    (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0<n → (P n ↔ P 1)) ↔
      ∀ c : ℕ, Support c → ¬OneFamilyRetainedSource.ForwardPaid c →
        TriplingOneFamilySparseRequests.Q P c := by
  constructor
  · intro all c hc unpaid
    exact (OneFamilySourceDescentBypass.constant_iff_source_descent hp).mp all c (subsupport c hc) unpaid
  · intro gates n positive
    exact constant_of_owner_unpaid hp gates n positive

#print axioms constant_iff_arm_payment
#print axioms subsupport
end CollatzConjecture.OneFamilySourceArmPayment

import Collatz.Community.Ledger.OneFamilyOffsetSourceBypass
import Collatz.Community.Ledger.OneFamilySmallerPredecessorReturn
import Collatz.Community.Ledger.OneFamilyOffsetPhaseFourParentOmission

/-! Preserve the original retained-source induction and its offset bypass.
The additional exclusion uses the SAME request occurrence and a proven
smaller-unit source return, without changing Keep, its horizon or wallet. -/
set_option maxHeartbeats 400000
namespace CollatzConjecture.OneFamilySmallerPredecessorSourceBypass
open OneFamilyRetainedSource OneFamilyReduction

def SStarAvoidPredecessor (c : ℕ) : Prop :=
  ∃ q ∈ TriplingMersenneSupport.paperRequests, ∃ t : ℕ,
    0 < q.parentStride ∧
    TriplingOneFamilySparseRequests.parent q t = c ∧ c % 144 = 10 ∧
    OneFamilyRetainedSource.live (TriplingOneFamilySparseRequests.source q t) ∧
    OneFamilyRetainedSource.Keep (TriplingOneFamilySparseRequests.source q t) ∧
    (¬ ∃ j : ℕ, TriplingOneFamilySparseRequests.source q t =
      1079428281107955455 + 2^60*j) ∧
    ¬ ∃ r : ℕ, TriplingOneFamilySparseRequests.source q t =
      8520117882849994507915935 + 49629490343711156465565696*r

private theorem offset_constant {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (n : ℕ) (unitIH : ∀ m : ℕ, 0 < m → m < n → m % 3 ≠ 0 → (P m ↔ P 1))
    (offset : ∃j : ℕ,n=1079428281107955455+2^60*j) : P n↔P 1 := by
  obtain ⟨j,rfl⟩ := offset
  have meet := TriplingOriginalOffsetSourceMeet.original_offset_source_meet j
  dsimp only at meet
  have left := OneFamilyChainEndToEnd.label_iterate hp 60 (1079428281107955455+2^60*j)
  have right := OneFamilyChainEndToEnd.label_iterate hp 4 (749476379949104527+16*3^35*j)
  rw [meet.1] at left
  exact (left.trans right.symm).trans
    (unitIH _ meet.2.1 meet.2.2.1 (fun h=>meet.2.2.2 (Nat.dvd_of_mod_eq_zero h)))

private theorem predecessor_constant {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (n : ℕ) (unitIH : ∀ m : ℕ, 0 < m → m < n → m % 3 ≠ 0 → (P m ↔ P 1))
    (member : ∃ r : ℕ, n=8520117882849994507915935+49629490343711156465565696*r) :
    P n ↔ P 1 := by
  obtain ⟨r,rfl⟩ := member
  have raw : 76211539649138025927327+86162309624498535530496*(8+9*(10+64*r)) =
      8520117882849994507915935+49629490343711156465565696*r := by ring
  have earlier : ∀ m : ℕ, 0 < m →
      m < 76211539649138025927327+86162309624498535530496*(8+9*(10+64*r)) →
      m % 3 ≠ 0 → (P m ↔ P 1) := by simpa only [raw] using unitIH
  have paid := (OneFamilySmallerPredecessorReturn.source_and_second_helper_of_earlier hp r earlier).1
  simpa only [raw] using paid

private theorem restricted_predecessor {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (gates : ∀ c, SStarAvoidPredecessor c → ¬ ForwardPaid c → TriplingOneFamilySparseRequests.Q P c) :
    ∀ n, 0 < n → Keep n → (P n ↔ P 1) := by
  have L := laws_of_invariant hp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro pn kn
  have unitIH : ∀ m, 0 < m → m < n → m % 3 ≠ 0 → (P m ↔ P 1) :=
    fun m pm lt um => IH m lt pm (Or.inr (Or.inl um))
  by_cases predecessor : ∃ r : ℕ, n=8520117882849994507915935+49629490343711156465565696*r
  · exact predecessor_constant hp n unitIH predecessor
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
        · exact gates _ ⟨q, hq, t', spos, rfl, prof, by rw [hs]; exact lv, by rw [hs]; exact kn, by rw [hs]; exact offset, by rw [hs]; exact predecessor⟩ paid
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

private theorem constant_of_predecessor_unpaid {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (gates : ∀ c, SStarAvoidPredecessor c → ¬ ForwardPaid c → TriplingOneFamilySparseRequests.Q P c)
    (n : ℕ) (pn : 0 < n) : P n ↔ P 1 := by
  by_cases kn : Keep n
  · exact restricted_predecessor hp gates n pn kn
  · have o : n % 2 = 1 := by
      by_contra h
      exact kn (Or.inl (by omega))
    have e := hp n
    rw [step_odd o] at e
    exact e.trans (restricted_predecessor hp gates _ (by omega) (Or.inr (Or.inl (by omega))))

theorem constant_iff_predecessor_unpaid {P : ℕ → Prop}
    (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → (P n ↔ P 1)) ↔
      ∀ c : ℕ, SStarAvoidPredecessor c → ¬ OneFamilyRetainedSource.ForwardPaid c →
        TriplingOneFamilySparseRequests.Q P c
 := by
  constructor
  · intro all c hc _
    obtain ⟨q,hq,t,stride,eqn,prof,lv,keep,avoid,predecessor⟩ := hc
    exact (all c (by omega)).trans (all (9*c-1) (by omega)).symm
  · intro gates n positive
    exact constant_of_predecessor_unpaid hp gates n positive

open TriplingOneFamilySparseRequests
open private A S q0 q254 q11400 all_requests from
  Collatz.Community.Ledger.OneFamilyOffsetPhaseFourParentOmission
open private affine_drop miss_sound from
  Collatz.Community.Ledger.OneFamilyScaledOffsetParentOmission

private theorem original_q0_drop (m : ℕ) :
    drops (812923089590805609891495 + 919064635994651045658624*m)
      (Nat.size (812923089590805609891495 + 919064635994651045658624*m))
      (812923089590805609891495 + 919064635994651045658624*m) = true := by
  apply affine_drop 812923089590805609891495 919064635994651045658624
    12 (919064635994651045658624 / 2^12)
  all_goals decide +kernel

private theorem predecessor_contact0 (t r : ℕ)
    (contact : parent q0 t = A + S*(98 + 576*r)) :
    drops (source q0 t) (Nat.size (source q0 t)) (source q0 t) = true := by
  have param : t = 157779960793518416813257 + 919064635994651045658624*r := by
    change 154 + 144*t = 203230772397701402472874 +
      229766158998662761414656*(98 + 576*r) at contact
    omega
  have src : source q0 t = 812923089590805609891495 +
      919064635994651045658624*(98 + 576*r) := by
    change 615 + 576*t = 812923089590805609891495 +
      919064635994651045658624*(98 + 576*r)
    rw [param]
    ring
  rw [src]
  exact original_q0_drop (98 + 576*r)

private theorem predecessor_contact254 (t r : ℕ)
    (contact : parent q254 t = A + S*(98 + 576*r)) :
    source q254 t = 8520117882849994507915935 + 49629490343711156465565696*r := by
  have param : t = 51360664320806776305 + 299174686196175470592*r := by
    change 618922 + 442368*t = 203230772397701402472874 +
      229766158998662761414656*(98 + 576*r) at contact
    omega
  change 232095 + 165888*t = 8520117882849994507915935 + 49629490343711156465565696*r
  rw [param]
  ring

private theorem predecessor_contact11400 (t r : ℕ)
    (contact : parent q11400 t = A + S*(98 + 576*r)) :
    source q11400 t = 1079428281107955455 + 2^60*(24028 + 139968*r) := by
  have param : t = 55667031051019214 + 324259173170675712*r := by
    change 802645930 + 408146688*t = 203230772397701402472874 +
      229766158998662761414656*(98 + 576*r) at contact
    omega
  change 978687 + 497664*t = 1079428281107955455 + 2^60*(24028 + 139968*r)
  rw [param]
  ring

theorem owner11400_predecessor_phase_not_requested (r : ℕ) :
    ¬ OneFamilySmallerPredecessorSourceBypass.SStarAvoidPredecessor
      (22720314354266652021109162 + 132345307583229750574841856*r) := by
  intro requested
  obtain ⟨q,mem,t,_,contact,_,live,_,offset,predecessor⟩ := requested
  have contact' : parent q t = A + S*(98 + 576*r) := by
    rw [contact]
    simp only [A,S]
    ring
  rcases all_requests q mem with h | h | h | h
  · subst q
    have drop := predecessor_contact0 t r contact'
    unfold OneFamilyRetainedSource.live at live
    rw [drop] at live
    contradiction
  · subst q
    exact predecessor ⟨r,predecessor_contact254 t r contact'⟩
  · subst q
    exact offset ⟨24028 + 139968*r,predecessor_contact11400 t r contact'⟩
  · exact miss_sound A S q h t (98 + 576*r) contact'

end CollatzConjecture.OneFamilySmallerPredecessorSourceBypass
#print axioms CollatzConjecture.OneFamilySmallerPredecessorSourceBypass.SStarAvoidPredecessor
#print axioms CollatzConjecture.OneFamilySmallerPredecessorSourceBypass.constant_iff_predecessor_unpaid
#print axioms CollatzConjecture.OneFamilySmallerPredecessorSourceBypass.owner11400_predecessor_phase_not_requested

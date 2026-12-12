import Collatz.Community.Ledger.OneFamilyRowThreeSourceBypass
import Collatz.Community.Ledger.OneFamilyDoubleVisitorReturn

namespace CollatzConjecture.OneFamilyDoubleVisitorSourceBypass
open OneFamilyRetainedSource OneFamilyReduction
open private offset_constant from Collatz.Community.Ledger.OneFamilyOwnerReturnSourceBypass
open private paidPhase owner_label from Collatz.Community.Ledger.OneFamilyTernaryOwnerSourceBypass
set_option maxHeartbeats 400000

def SStarAvoidDoubleVisitor (c : ℕ) : Prop :=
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
    ¬ ∃ r : ℕ, TriplingOneFamilySparseRequests.source q t = SparseOwnerReturns.source (53135+59049*(1208+2187*r))

private theorem restricted_owner {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (gates : ∀ c, SStarAvoidDoubleVisitor c → ¬ ForwardPaid c → TriplingOneFamilySparseRequests.Q P c) :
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
  by_cases doubleHit : ∃ r : ℕ, n = SparseOwnerReturns.source (53135+59049*(1208+2187*r))
  · obtain ⟨r, rfl⟩ := doubleHit
    exact OneFamilyDoubleVisitorReturn.source_label hp r (fun y py lt ky => IH y lt py ky)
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
        · exact gates _ ⟨q, hq, t', spos, rfl, prof, by rw [hs]; exact lv, by rw [hs]; exact kn, by rw [hs]; exact offset, by rw [hs]; exact owner, by rw [hs]; exact visitor, by rw [hs]; exact doubleHit⟩ paid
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
    (gates : ∀ c, SStarAvoidDoubleVisitor c → ¬ ForwardPaid c → TriplingOneFamilySparseRequests.Q P c)
    (n : ℕ) (pn : 0 < n) : P n ↔ P 1 := by
  by_cases kn : Keep n
  · exact restricted_owner hp gates n pn kn
  · have o : n % 2 = 1 := by
      by_contra h
      exact kn (Or.inl (by omega))
    have e := hp n
    rw [step_odd o] at e
    exact e.trans (restricted_owner hp gates _ (by omega) (Or.inr (Or.inl (by omega))))

theorem constant_iff_double_visitor_unpaid {P : ℕ → Prop}
    (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → (P n ↔ P 1)) ↔
      ∀ c : ℕ, SStarAvoidDoubleVisitor c → ¬ OneFamilyRetainedSource.ForwardPaid c →
        TriplingOneFamilySparseRequests.Q P c
 := by
  constructor
  · intro all c hc _
    obtain ⟨q,hq,t,stride,eqn,prof,lv,keep,avoid,owner,visitor,doubleHit⟩ := hc
    exact (all c (by omega)).trans (all (9*c-1) (by omega)).symm
  · intro gates n positive
    exact constant_of_owner_unpaid hp gates n positive

open TriplingOneFamilySparseRequests
open private A S q0 q254 q11400 all_requests from
  Collatz.Community.Ledger.OneFamilyOffsetPhaseFourParentOmission
open private predecessor_contact0 predecessor_contact254 predecessor_contact11400 from
  Collatz.Community.Ledger.OneFamilyOwnerReturnSourceBypass
open private miss_sound from Collatz.Community.Ledger.OneFamilyScaledOffsetParentOmission

/-- Each request for this parent is removed throughout the whole progression. -/
theorem owner_parent_omitted (r : ℕ) :
    ¬ SStarAvoidDoubleVisitor (203230772397701402472874 + 229766158998662761414656*(53135+59049*(1208+2187*r))) := by
  let m := 53135+59049*(1208+2187*r)
  intro requested
  obtain ⟨q,mem,t,_,contact,_,alive,_,offset,_,_,excluded⟩ := requested
  have hit : parent q t=A+S*m := contact
  rcases all_requests q mem with h | h | h | h
  · subst q
    have drops := predecessor_contact0 t m hit
    unfold OneFamilyRetainedSource.live at alive
    rw [drops] at alive
    contradiction
  · subst q
    exact excluded ⟨r,predecessor_contact254 t m hit⟩
  · subst q
    exact offset ⟨214+243*m,predecessor_contact11400 t m hit⟩
  · exact miss_sound A S q h t m hit

section
namespace CofinalWitness
open Function OneFamilyRetainedSource
open private safe run from Collatz.Community.Ledger.OneFamilyRowThreeRetainedVisitor
open private Prefix prefix_ge odd_run survives binaryPower binaryPower_spec row_member row_term from
  Collatz.Community.Ledger.OneFamilyCofinalRetainedSource
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private def owner (q : ℕ) := 195830983421+247669456896*q
private def F (q : ℕ) := 17813091259206562254660947621110601+22528399544939174411840147874772641*q
private def Y (q : ℕ) := 17775933974825563640162480610327327+22481406345591620468079990587523072*q
private def originalThree (q : ℕ) := 25309874741499679479840719462751215+32009658644406818986777955348250624*q

private theorem n_eq (q : ℕ) : SparseOwnerReturns.source (owner q)=
    16873249827666452986560479641834143+21339772429604545991185303565500416*q := by
  unfold SparseOwnerReturns.source owner
  ring

private theorem drop_at {k a s q : ℕ} (pk : k≤Nat.size a) (_pa : 0<a)
    (meet : shortcutStep^[k] (a+s*q)=F q) (low : F q<a+s*q) : ¬live (a+s*q) := by
  intro h
  have grow : Nat.size a≤Nat.size (a+s*q) := Nat.size_le.mpr
    (lt_of_le_of_lt (by omega : a≤a+s*q) (Nat.size_le.mp (le_refl _)))
  have paid := safe (a+s*q) _ _ (by omega) h k (pk.trans grow)
  rw [meet] at paid
  exact (Nat.not_lt.mpr paid) low

private theorem original_drop (q : ℕ) : ¬live (originalThree q) := by
  unfold originalThree
  apply drop_at (k:=75) (by decide) (by decide)
  · exact run 75 _ _ _ _ q (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · dsimp [F];omega

private theorem stays {k a s q h : ℕ} (start : Prefix k a s) (depth : 2≤k)
    (base : shortcutStep^[k] a=17813091259206562254660947621110601)
    (slope : shortcutSlope k a*(s/2^k)=22528399544939174411840147874772641)
    (shape : F q+1=3*2^h) : live (a+s*q) := by
  have hit := run k a s _ _ q (start ⟨k,by omega⟩).1 base slope
  change shortcutStep^[k] (a+s*q)=F q at hit
  have low : a+s*q≤F q := hit ▸ prefix_ge start q k le_rfl
  have horizon : Nat.size (a+s*q)≤h+2 := by
    apply Nat.size_le.mpr;rw [pow_add];change a+s*q<2^h*4;omega
  apply survives
  intro i hi
  by_cases early : i≤k
  · exact prefix_ge start q i early
  let z:=i-k
  have hz : z≤h := by dsimp [z];omega
  have split : i=z+k := by dsimp [z];omega
  have mul : 2^z*(3*2^(h-z))=3*2^h := by
    rw [show 2^z*(3*2^(h-z))=3*(2^z*2^(h-z)) by ac_rfl,←pow_add,show z+(h-z)=h by omega]
  have pos : 0<3*2^(h-z) := by positivity
  have last : F q=2^z*(3*2^(h-z))-1 := by rw [mul];omega
  rw [split,iterate_add_apply,hit,last,odd_run z _ pos]
  have := Nat.mul_le_mul_right (3*2^(h-z)) (Nat.pow_le_pow_left (by decide : 2≤3) z)
  omega

private theorem misses (q : ℕ) : ¬SparseOwnerReturns.Covered (owner q) := by
  have addr : (owner q)%512=253 := by dsimp [owner];omega
  rintro ⟨p,mem,a,eq⟩
  simp only [SparseOwnerReturns.phases,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h <;> subst p <;> norm_num at eq <;> omega

private abbrev modulus : ℕ := 16423203268260658146231467800709255289
private abbrev period : ℕ := 10948802178840438764154311867139503526
private abbrev exponent : ℕ := 3427208969056065641270782806279808070
private abbrev target : ℕ := 8529182191588389839897742928496019379

private theorem shape (L : ℕ) : ∃ j h : ℕ, L<j ∧ 9≤h ∧ F (1135+2187*j)+1=3*2^h := by
  have cert (a b : ℕ) (bits : a<2^125) (value : binaryPower modulus 125 a=b) :
      2^a ≡ b [MOD modulus] := by
    have spec := (binaryPower_spec modulus 125 a bits).symm
    rwa [value] at spec
  have initial := cert exponent target (by decide) (by decide +kernel)
  have cycle := cert period 1 (by decide) (by decide +kernel)
  let k := 9+target+modulus*(L+1)
  let h := exponent+period*k
  have eq : 2^h ≡ target [MOD modulus] := by
    simpa only [h,pow_add,pow_mul,one_pow,mul_one] using initial.mul (cycle.pow k)
  have enough : k≤h := by
    exact (Nat.le_mul_of_pos_left k (by decide : 0 < period)).trans (Nat.le_add_left _ _)
  change 2^h%modulus=target%modulus at eq
  rw [show target % modulus = target by decide] at eq
  let j := 2^h/modulus
  have dec := Nat.mod_add_div (2^h) modulus
  rw [eq] at dec
  change target+modulus*j=2^h at dec
  have growing := Nat.lt_two_pow_self (n:=h)
  dsimp only [k,target,modulus] at enough
  dsimp only [target,modulus] at dec
  refine ⟨j,h,?_,?_,?_⟩
  · omega
  · omega
  · dsimp only [F];omega

private theorem cofinal_retained (L : ℕ) : ∃ r : ℕ, L<r ∧
    let m:=53135+59049*(1208+2187*r)
    m%59049=53135 ∧ m%512=253 ∧ ¬SparseOwnerReturns.Covered m ∧
    OneFamilyRetainedSource.live (SparseOwnerReturns.source m) ∧
    OneFamilyRetainedSource.live (80288700206499319495455+90771815900706276114432*m) ∧
    OneFamilyRetainedSource.Keep (SparseOwnerReturns.source m) ∧
    ¬OneFamilyRetainedSource.live (114317309473707038890991+129243464436747803295744*m) := by
  obtain ⟨k,h,large,_,aligned⟩ := shape L
  let q := 1135+2187*k
  let r := 2178258+4194304*k
  let m := 53135+59049*(1208+2187*r)
  have same : m=owner q := by dsimp [m,r,q,owner];omega
  have ns : live (SparseOwnerReturns.source (owner q)) := by
    rw [n_eq]
    exact stays (k:=76) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) aligned
  have ys : live (Y q) :=
    stays (k:=84) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) aligned
  have keep : Keep (SparseOwnerReturns.source (owner q)) := by
    right;right
    let i:=5807921021882184568+6566248256706183168*(owner q)
    refine ⟨(28347,3399,3456),row_member,26031,13122,row_term,i,?_,?_,?_⟩
    · dsimp [i,owner,SparseOwnerReturns.source];ring
    · convert ys using 1
      dsimp [start,stride,i,owner,Y];ring
    · dsimp [start,stride,i,owner,SparseOwnerReturns.source];omega
  refine ⟨r,by dsimp [r];omega,?_⟩
  change m%59049=53135 ∧ m%512=253 ∧ ¬SparseOwnerReturns.Covered m ∧
    live (SparseOwnerReturns.source m) ∧ live (80288700206499319495455+90771815900706276114432*m) ∧
    Keep (SparseOwnerReturns.source m) ∧ ¬live (114317309473707038890991+129243464436747803295744*m)
  have yid : 80288700206499319495455+90771815900706276114432*m=Y q := by rw [same];dsimp [owner,Y];ring
  have xid : 114317309473707038890991+129243464436747803295744*m=originalThree q := by rw [same];dsimp [owner,originalThree];ring
  rw [yid,xid,same]
  exact ⟨by dsimp [owner,q];omega,by dsimp [owner,q];omega,misses q,ns,ys,keep,original_drop q⟩

end CofinalWitness
end

open private retainedRequest request_member from Collatz.Community.Ledger.OneFamilyCofinalRetainedSource

set_option maxHeartbeats 3000000 in
private theorem previous_support (L : ℕ) : ∃ r : ℕ, L < r ∧
    OneFamilyRowThreeSourceBypass.SStarAvoidRowThree
      (203230772397701402472874+229766158998662761414656*(53135+59049*(1208+2187*r))) := by
  obtain ⟨r,large,ternary,_,binary,alive,_,kept,rowCold⟩ :=
    CofinalWitness.cofinal_retained L
  let j := 1208+2187*r
  let m := 53135+59049*j
  let k := 459415627707477489+519400496868360192*m
  have src : source retainedRequest k=SparseOwnerReturns.source m := by
    dsimp [source,retainedRequest,k,SparseOwnerReturns.source];ring
  have par : parent retainedRequest k=203230772397701402472874+229766158998662761414656*m := by
    dsimp [parent,retainedRequest,k];ring
  refine ⟨r,large,retainedRequest,request_member,k,by decide,par,by omega,
    src ▸ alive,src ▸ kept,?_,?_,?_⟩
  · rintro ⟨i,eq⟩
    rw [src] at eq
    unfold SparseOwnerReturns.source at eq
    omega
  · rintro ⟨i,hit,eq⟩
    rw [src] at eq
    unfold SparseOwnerReturns.source at eq
    have same : i=m := by omega
    rw [same] at hit
    change m%59049=53135 at ternary
    rcases hit with h|h|h|h|h
    · exact binary h
    all_goals norm_num [ternary] at h
  · rintro ⟨i,oldLive,eq⟩
    rw [src] at eq
    unfold SparseOwnerReturns.source at eq
    have same : i=j := by dsimp only [m] at eq;omega
    subst i
    apply rowCold
    have arith : 114317309473707038890991+129243464436747803295744*m =
        6867465800156068235158248431+7631697331525521036810387456*j := by dsimp only [m];ring
    change OneFamilyRetainedSource.live (114317309473707038890991+129243464436747803295744*m)
    rwa [arith]

/-- The guarded support is contained in the earlier visitor support. Arbitrarily
    large parameters in the new whole family are present in that earlier support. -/
theorem cofinal_proper_subsupport :
    (∀ c : ℕ, SStarAvoidDoubleVisitor c → OneFamilyRowThreeSourceBypass.SStarAvoidRowThree c) ∧
    (∀ L : ℕ, ∃ r : ℕ, L < r ∧
      let b := 203230772397701402472874+229766158998662761414656*(53135+59049*(1208+2187*r))
      OneFamilyRowThreeSourceBypass.SStarAvoidRowThree b ∧ ¬SStarAvoidDoubleVisitor b) := by
  constructor
  · rintro c ⟨q,hq,t,hs,he,hc,alive,kept,offset,owner,visitor,_⟩
    exact ⟨q,hq,t,hs,he,hc,alive,kept,offset,owner,visitor⟩
  · intro L
    obtain ⟨r,large,old⟩ := previous_support L
    exact ⟨r,large,old,owner_parent_omitted r⟩

#print axioms cofinal_proper_subsupport
#print axioms constant_iff_double_visitor_unpaid
#print axioms owner_parent_omitted
end CollatzConjecture.OneFamilyDoubleVisitorSourceBypass

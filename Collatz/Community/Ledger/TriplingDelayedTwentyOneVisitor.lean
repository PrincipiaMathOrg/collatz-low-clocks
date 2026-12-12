import Collatz.Community.Ledger.TriplingTwentyOneVisitor

/-! Transfer a paid common-descendant certificate across an arbitrary upper prefix.
The five-step instance applies even when the earlier two-step parameter is odd. -/
namespace CollatzConjecture.DelayedTwentyOneVisitor
open Function TriplingForwardEndpointResidual TriplingOneFamilySparseRequests
open private odd_tower iter_pos drops_of_iterate noWord_of_congruence from
  Collatz.Community.Ledger.TriplingForwardEndpointResidual
open private step_even step_odd from Collatz.Community.Ledger.TriplingSynchronizedCollateralReturn
open private step_of_host_test from Collatz.Community.Ledger.TriplingSynchronizedCollateralResidual
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

theorem step_of_prefix {k h l r w t : ℕ} (wp : 0<w) (ap : 0<2^r*w-1)
    (pre : shortcutStep^[h] (9*(10+144*k)-1)=2^(r+21)*w-1)
    (phase : 3^r*w=8571+2^104*t)
    (cost : 196609*(2^r*w-1)≤10+144*k)
    (low : 196609*shortcutStep^[l] (10+144*k)≤10+144*k)
    {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) : OneFamilyBoundedRank.Step P k := by
  let a := 2^r*w-1
  have meet : shortcutStep^[104+(r+21)+h] (9*(10+144*k)-1)=shortcutStep^[104+r] a := by
    rw [iterate_add_apply,pre,iterate_add_apply,odd_tower (r+21) w wp,
      iterate_add_apply,show a=2^r*w-1 from rfl,odd_tower r w wp,pow_add]
    rw [show 3^r*3^21*w=3^21*(3^r*w) by ring,phase]
    exact TwentyOneVisitor.tail t
  intro _ label
  have lhs := (TriplingResidualFirstPassage.label hp l (10+144*k)).trans
    (label _ (iter_pos l _ (by omega)) low)
  have upper := TriplingResidualFirstPassage.label hp (104+(r+21)+h) (9*(10+144*k)-1)
  rw [meet] at upper
  exact lhs.trans (upper.trans ((TriplingResidualFirstPassage.label hp (104+r) a).symm.trans
    (label a ap cost))).symm

theorem upper_five (j : ℕ) :
    shortcutStep^[5] (9*(10+144*(2*j))-1)=76+2187*j := by
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep _)))) = _
  rw [show 9*(10+144*(2*j))-1=2*(44+1296*j)+1 by omega,step_odd,
    show 3*(44+1296*j)+2=2*(67+1944*j) by omega,step_even,
    show 67+1944*j=2*(33+972*j)+1 by omega,step_odd,
    show 3*(33+972*j)+2=2*(50+1458*j)+1 by omega,step_odd,
    show 3*(50+1458*j)+2=2*(76+2187*j) by omega,step_even]

theorem lower_sixty_two (z : ℕ) :
    196609*shortcutStep^[62] (3833582616141285418+2^62*z)<3833582616141285418+2^62*z := by
  rw [shortcutIterate_add_pow]
  have v : shortcutStep^[62] 3833582616141285418=19016922123055 := by decide +kernel
  have d : shortcutSlope 62 3833582616141285418=22876792454961 := by decide +kernel
  rw [v,d]
  omega

def Paid (k : ℕ) : Prop := ∃ j r w t z : ℕ, k=2*j ∧ 0<2^r*w-1 ∧
  77+2187*j=2^(r+21)*w ∧ 3^r*w=8571+2^104*t ∧
  10+144*k=3833582616141285418+2^62*z

theorem paid_of_phase {j r w t : ℕ} (hr : 41≤r) (wp : 0<w)
    (run : 77+2187*j=2^(r+21)*w) (phase : 3^r*w=8571+2^104*t) : Paid (2*j) := by
  let B := 10+144*(2*j)
  let m : ℕ := 2^62
  let c : ℕ := 3833582616141285418
  have hd : m ∣ 2^(r+21)*w := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) w
  have shape : 243*B+34=32*(77+2187*j) := by dsimp [B]; omega
  have hz : (243*B+34) ≡ 0 [MOD m] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    rw [shape,run]
    exact dvd_mul_of_dvd_right hd _
  have hc : (243*c+34) ≡ 0 [MOD m] := by decide +kernel
  have cancel := Nat.ModEq.add_right_cancel' 34 (hz.trans hc.symm)
  have residue : B % m=c := by
    have he := Nat.ModEq.cancel_left_of_coprime (by decide +kernel : m.gcd 243=1) cancel
    exact Eq.trans (show B%m=c%m from he) (by decide +kernel : c%m=c)
  have nontrivial := (Nat.one_lt_two_pow (by omega : r≠0)).trans_le
    (Nat.le_mul_of_pos_right _ wp)
  refine ⟨j,r,w,t,B/m,rfl,by omega,run,phase,?_⟩
  exact (Nat.mod_add_div B m).symm.trans (by rw [residue])

theorem original_step {k : ℕ} (hit : Paid k) {P : ℕ→Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) : OneFamilyBoundedRank.Step P k := by
  obtain ⟨j,r,w,t,z,rfl,ap,run,phase,lower⟩ := hit
  have wp : 0<w := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at ap
  have pre := upper_five j
  rw [show 76+2187*j=2^(r+21)*w-1 by clear * - run; omega] at pre
  have sc : 77+2187*j=2097152*(2^r*w) := by rw [run,pow_add]; ring
  have cost : 196609*(2^r*w-1)≤10+144*(2*j) := by clear * - sc; omega
  have low : 196609*shortcutStep^[62] (10+144*(2*j))≤10+144*(2*j) := by
    rw [lower]
    exact (lower_sixty_two z).le
  exact step_of_prefix (k:=2*j) (h:=5) (l:=62) (r:=r) (w:=w) (t:=t)
    wp ap pre phase cost low hp

def Remaining (k : ℕ) := TwentyOneVisitor.Remaining k ∧ ¬Paid k

theorem collatz_iff_remaining :
    (∀ n, 0<n → ReachesOne n) ↔ ∀ k, Remaining k →
      (ReachesOne (10+144*k) ↔ ReachesOne (9*(10+144*k)-1)) := by
  constructor
  · intro all k h
    exact TwentyOneVisitor.collatz_iff_remaining.mp all k h.1
  · intro rest
    apply OneFamilyReduction.collatz_of_profile214
    apply OneFamilyBoundedRank.family_of_step
      (fun _ hp n hn hq => OneFamilyReduction.bounded_cover hp n hn hq)
      TriplingResidualFirstPassage.invariant
    intro k
    by_cases later : Paid k
    · exact original_step later TriplingResidualFirstPassage.invariant
    by_cases first : TwentyOneVisitor.Paid k
    · exact TwentyOneVisitor.original_step first TriplingResidualFirstPassage.invariant
    by_cases good' : good k
    · exact step_of_host_test TriplingResidualFirstPassage.invariant good'
    by_cases coll : SynchronizedCollateral.ClockTwoPaid k
    · obtain ⟨L,r,w,a,H,hh,wp,odd,shape,tower,ter,gain⟩ := coll
      exact SynchronizedCollateral.paid_meeting_step L r w k a H hh wp odd shape tower ter gain _
        TriplingResidualFirstPassage.invariant
    · intro _ _
      exact rest k ⟨⟨⟨good',coll⟩,first⟩,later⟩

private def j0 : ℕ := 40147960984849676498624426946467646271960779528250775339110011932156465312209338582884231461348853043725321643550136802983766933469149997419874247084964730937321037029627888723921009943161
private def w0 : ℕ := 6548690966685272046403243664377308929
private def k0 : ℕ := 2*j0
private def B0 : ℕ := 10+144*k0

private theorem new_paid : Paid k0 :=
  ⟨j0,491,w0,(3^491*w0)/2^104,B0/2^62,rfl,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem sparse_at : TriplingMersenneSupport.S B0 := by
  let ray : RequestRay := ⟨615,576,154,144⟩
  let j := k0-1
  have reg : TriplingMersenneSupport.paperRequests[0]?=some ray := rfl
  have hit : parent ray j=B0 := by decide +kernel
  change sparse Nat.size TriplingMersenneSupport.paperRequests B0 = true
  rw [←hit]
  apply sparse_of_request (List.mem_of_getElem? reg) (by decide) (by decide +kernel)
  decide +kernel

private theorem old_fails : ¬good k0 := by
  intro h
  change (_ ∨ _) ∧ (forwardTest B0 (9*B0-1) ∨ wordTest (6*B0-1)) at h
  obtain f|w := h.2
  · obtain ⟨i,cl,pos,cost⟩ := f
    have bound : shortcutStep^[i] (9*B0-1)<B0 := by clear * - pos cost; omega
    have noDrop : drops B0 (B0.log2+1) (9*B0-1)=false := by decide +kernel
    rw [drops_of_iterate cl pos bound] at noDrop
    contradiction
  · exact noWord_of_congruence (q:=9) (x:=6*B0-1) (by decide)
      (by decide +kernel) (by decide +kernel) w

private theorem excludes_two (j : ℕ) : ¬ TwentyOneVisitor.Paid (2*j) ∧
    ¬ SynchronizedCollateral.ClockTwoPaid (2*j) := by
  have nodiv : ¬32 ∣ 27*(10+144*(2*j))+2 := by omega
  constructor
  · rintro ⟨r,w,_,_,_,sh,_⟩
    rw [pow_succ] at sh
    apply nodiv
    exact ⟨2^(r+18)*w,by rw [sh]; ring⟩
  · rintro ⟨L,r,w,a,H,hh,wp,odd,sh,tower,ter,gain⟩
    have le : 1≤L := by omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [pow_add] at sh
    apply nodiv
    exact ⟨2^i*w,by rw [sh]; ring⟩

theorem sparse_strict : ∃ k, TriplingMersenneSupport.S (10+144*k) ∧
    TwentyOneVisitor.Remaining k ∧ Paid k :=
  ⟨k0,sparse_at,⟨⟨old_fails,(excludes_two j0).2⟩,(excludes_two j0).1⟩,new_paid⟩

#print axioms original_step
#print axioms collatz_iff_remaining
#print axioms sparse_strict
end CollatzConjecture.DelayedTwentyOneVisitor

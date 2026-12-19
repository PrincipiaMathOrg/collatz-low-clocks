import Collatz.Community.Ledger.Row314FloorTerminalAudit
import Collatz.Community.Ledger.Row314OwnerFloorDiscount

namespace CollatzConjecture.Row314FloorTerminalPayment
open ThreeHeightSixGateCertificates (Form Gate value Avoids)
open Row314CommonRank (parent Below)
open Row314FootRank (Foot CompanionBook)
open Row314OwnTwoLift (OwnOne)
open Row314NestedSiblingRule (Mark price)
open Row314CompFiveData (header header_bound)
open Row314CompFiveGraph (Used)
open Row314RecursiveTerminalRays (Ray)
open Row314EnvelopePaths (Claim)
open Row314OwnerFloorDiscount (Floor)
open Row314FloorTerminalAudit (table pool safe all_sources qualified caller helper raw rawHelper owner)
open ThreeLowPairRank (Q)
open AffineHelperChain (Chain)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 90000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 4096

theorem sole {i z h t : ℕ} {d : Claim} (five : h%8=7)
    (chosen : Row314CompFiveLocate.pick (h/8)=some ⟨i,d,z⟩) (used : Used i z (value caller t)) :
    i=2453 ∧ d=owner ∧ z=1010+1024*t ∧ Floor (parent h) := by
  obtain ⟨_,selected,hdr,addr,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [chosen] at selected
  cases Option.some.inj selected
  change header i=some d at hdr
  change value d.form z=2098+2304*(h/8) at addr
  have phys : value d.form z=parent h := addr.trans (by unfold parent; omega)
  obtain ⟨f,listed,eq⟩ := Row314NestedOriginAudit.origins safe used hdr rfl
  have ok := List.all_eq_true.mp all_sources i (List.mem_range.mpr (header_bound hdr))
  rw [qualified,hdr] at ok
  have idx : i=2453 := by
    rcases Bool.or_eq_true_iff.mp ok with first | off
    · rcases Bool.or_eq_true_iff.mp first with empty | hit
      · change f∈pool d at listed
        cases pe : pool d with
        | nil => simp [pe] at listed
        | cons a rest => simp [pe] at empty
      · exact of_decide_eq_true hit
    · obtain ⟨flat,wrong⟩ := of_decide_eq_true off
      have phase := congrArg (·%2304) addr
      simp [value,Nat.add_mod,Nat.mul_mod,flat] at phase
      exact (wrong phase).elim
  subst i
  have known : header 2453=some owner := rfl
  obtain rfl : d=owner := Option.some.inj (hdr.symm.trans known)
  change f∈[raw] at listed
  obtain rfl : f=raw := List.mem_singleton.mp listed
  change 55921987198096786+230844665274826752*z=233209033914773116306+236384937241422594048*t at eq
  have input : z=1010+1024*t := by omega
  refine ⟨rfl,rfl,input,?_⟩
  apply (Row314FloorOrigins.floor_iff _).mpr
  refine Or.inr ⟨72737+73728*t,?_,(73728,72737),by decide +kernel,?_⟩
  · rw [←phys,input]
    change 1446706+5971968*(1010+1024*t)=82+288*(127+288*(72737+73728*t))
    omega
  · simp [Nat.ModEq]

theorem helper_ray : Ray 2453 rawHelper :=
  Ray.via (i:=2453) (j:=2106) (a:=40186) (s:=165888) (by decide +kernel)
    (.leaf (by decide +kernel) : Ray 2106 ⟨2632866706,9663676416⟩)

theorem helper_mark {extra : ℕ → Prop} (t : ℕ) (mark : Mark extra (value caller t)) :
    Mark extra (value helper t) := by
  obtain ⟨_,h,gd,res,five,⟨⟨i,d,z⟩,sel,used,_⟩,_⟩ := mark
  obtain ⟨rfl,rfl,rfl,fl⟩ := sole five sel used
  have sibling := Row314RecursiveTerminalRays.used helper_ray (1010+1024*t)
  have eq : value rawHelper (1010+1024*t)=value helper t := by
    change 388347133320082+1603087953297408*(1010+1024*t)=1619507179963702162+1641562064176545792*t
    omega
  rw [eq] at sibling
  exact Row314OwnerFloorDiscount.floor_mark gd res five fl sel sibling

def clear (g : Gate) : Bool :=
  decide (Avoids caller.constant caller.slope g.form.slope (g.form.constant%g.form.slope))

theorem registry {gs : List Gate} (book : CompanionBook gs) : gs.all clear=true := by
  cases book <;> decide +kernel

theorem outside (t : ℕ) : ¬Foot (value caller t) := by
  rintro ⟨gs,book,g,mem,con⟩
  exact (avoids_at (of_decide_eq_true (List.all_eq_true.mp (registry book) g mem)) t) con

theorem helper_in_foot (t : ℕ) : Foot (value helper t) := by
  refine ⟨Row314FootRank.b243_66,.of243_66,Row314FootRank.b243_66[5]'(by decide +kernel),
    List.getElem_mem (by decide +kernel),?_⟩
  change (1619507179963702162+1641562064176545792*t)%9663676416=12296543122%9663676416
  omega

theorem selected (t : ℕ) : Row314CompFiveLocate.pick (2618547+2654208*t)=
    some ⟨2453,owner,1010+1024*t⟩ := by
  apply Row314UniqueSelectedOwner.pick_exact (f:=⟨6033134386,6115295232⟩) (z:=t)
    (by decide +kernel) (by rfl) (by decide)
  · change 1446706+5971968*(1010+1024*t)=2098+2304*(2618547+2654208*t)
    omega
  · change 6033134386+6115295232*t=1446706+5971968*(1010+1024*t)
    omega

theorem old_threshold_fails (t : ℕ) : value helper t<2^35*(6033134386+6115295232*t) := by
  change 1619507179963702162+1641562064176545792*t<2^35*(6033134386+6115295232*t)
  omega

def circuit : Chain := ⟨caller,55,[⟨helper,false,51,51⟩],55⟩

/-- The unique possible owner is Floor-priced. No inclusion hypothesis on the
extra predicate is needed, even though this whole helper lies in Foot. -/
theorem physical_pay {extra P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : Below (price extra) P (value caller t)) : Q P (value caller t) := by
  classical
  have own : OwnOne (value caller t) := by
    change (233209033914773116306+236384937241422594048*t)%576=82 ∧
      (233209033914773116306+236384937241422594048*t)%147456≠65170
    omega
  apply Row314NestedPhysicalPayments.off_foot inv own (outside t) _ below
  intro mark ready
  have one : price extra (value caller t)=value caller t := Row314CostlyTerminalLift.at_discount mark
  have two : price extra (value helper t)=value helper t :=
    Row314CostlyTerminalLift.at_discount (helper_mark t mark)
  apply circuit.pay inv (by decide +kernel) t _ ready
  intro g mem
  obtain ⟨pos,lt,mod⟩ := circuit.small_values (by decide +kernel) t g mem
  have e : g=⟨helper,false,51,51⟩ := List.mem_singleton.mp mem
  subst g
  exact ⟨pos,mod,(two.trans_lt lt).trans_eq one.symm⟩

#print axioms sole
#print axioms helper_mark
#print axioms outside
#print axioms helper_in_foot
#print axioms selected
#print axioms old_threshold_fails
#print axioms physical_pay
end CollatzConjecture.Row314FloorTerminalPayment

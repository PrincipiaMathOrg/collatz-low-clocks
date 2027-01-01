import Collatz.Community.Ledger.Row314OwnGradeReplay
import Collatz.Community.Ledger.Row314FivePhysicalBounds
import Collatz.Community.Ledger.Row314CostedPointed

namespace CollatzConjecture.Row314DirectOwnBounds
open ThreeHeightSixGateCertificates (Form value)
open Row314FootOne (Ticket)
open Row314CommonRank (parent)
open private Tree Tree.leaf Tree.node atTree catalogue sub0 sub1 sub2 sub3 sub4 sub5 sub6 sub7 sub8 sub9 sub10 sub11 sub12 sub13 sub14 sub15 sub16 sub17 sub18 sub19 sub20 sub21 sub22 sub23 sub24 sub25 sub26 from
  Collatz.Community.Ledger.Row314OwnGradeReplay

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

private def Bounds (b g : ℕ) : Prop :=
  16*b<9*g ∧ (g%2304=2098 → 17260*b<g)

private def miss (m : ℕ) (g : Form) : Bool :=
  decide (g.slope%m=0 ∧ g.constant%m≠2098%m)

private def test (f : Form) (r : Ticket) : Bool :=
  let g := r.gate.form
  decide (16*f.constant<9*g.constant ∧ 16*f.slope≤9*g.slope) &&
    ((miss 2304 g || miss 576 g) ||
      decide (17260*f.constant<g.constant ∧ 17260*f.slope≤g.slope))

private theorem miss_value {g : Form} {m : ℕ} (check : miss m g=true) (u : ℕ)
    (divides : m ∣ 2304) (phase : value g u%2304=2098) : False := by
  obtain ⟨flat,different⟩ := of_decide_eq_true check
  have phase' : value g u%m=2098%m := by
    rw [←phase,Nat.mod_mod_of_dvd _ divides]
  apply different
  simpa only [value,Nat.add_mod,Nat.mul_mod,flat,zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] using phase'

private theorem test_bounds {f : Form} {r : Ticket} (check : test f r=true) (u : ℕ) :
    Bounds (value f u) (value r.gate.form u) := by
  obtain ⟨base,mods⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨offset,stride⟩ := of_decide_eq_true base
  constructor
  · have sum := Nat.add_lt_add_of_lt_of_le offset (Nat.mul_le_mul_right u stride)
    simpa only [value,Nat.mul_add,←Nat.mul_assoc] using sum
  · intro phase
    rcases Bool.or_eq_true_iff.mp mods with bad | grows
    · rcases Bool.or_eq_true_iff.mp bad with m1 | m2
      · exact (miss_value m1 u (dvd_refl _) phase).elim
      · exact (miss_value m2 u (by decide : 576 ∣ 2304) phase).elim
    · obtain ⟨offset',stride'⟩ := of_decide_eq_true grows
      have sum := Nat.add_lt_add_of_lt_of_le offset' (Nat.mul_le_mul_right u stride')
      simpa only [value,Nat.mul_add,←Nat.mul_assoc] using sum

private noncomputable def Good {a d : ℕ} (tr : Tree a d) : Bool := by
  induction tr with
  | @leaf a d rs cs clock level period cert decreases bases =>
    exact rs.all (test ⟨a+d*cs.length,d⟩)
  | @node a d zero one two ih0 ih1 ih2 =>
    exact ih0 && (ih1 && ih2)

private theorem tree_bounds {a d : ℕ} (tree : Tree a d) :
    Good tree=true → ∀ t g, g∈atTree tree t → Bounds (a+d*t) g := by
  induction tree with
  | @leaf a d rs cs clock level period cert decreases bases =>
    intro ok t g hit
    by_cases small : t<cs.length
    · simp only [atTree,if_pos small,List.not_mem_nil] at hit
    · simp only [atTree,if_neg small] at hit
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hit
      have same : value (⟨a+d*cs.length,d⟩ : Form) (t-cs.length)=a+d*t := by
        have add : cs.length+(t-cs.length)=t := by omega
        change (a+d*cs.length)+d*(t-cs.length)=a+d*t
        rw [Nat.add_assoc,←Nat.mul_add,add]
      have price := test_bounds (f:=⟨a+d*cs.length,d⟩) (r:=r) (List.all_eq_true.mp ok r hr) (t-cs.length)
      rw [same] at price
      exact price
  | @node a d zero one two ih0 ih1 ih2 =>
    intro ok t g hit
    obtain ⟨ok0,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ok1,ok2⟩ := Bool.and_eq_true_iff.mp rest
    by_cases z : t%3=0
    · have eq : t=3*(t/3) := by omega
      have same : a+d*t=a+(3*d)*(t/3) := calc
        _ = a+d*(3*(t/3)) := congrArg (fun t => a+d*t) eq
        _ = _ := by ring
      rw [same]
      exact ih0 ok0 (t/3) g (by simpa only [atTree,if_pos z] using hit)
    by_cases o : t%3=1
    · have eq : t=3*(t/3)+1 := by omega
      have same : a+d*t=(a+d)+(3*d)*(t/3) := calc
        _ = a+d*(3*(t/3)+1) := congrArg (fun t => a+d*t) eq
        _ = _ := by ring
      rw [same]
      exact ih1 ok1 (t/3) g (by simpa only [atTree,if_neg z,if_pos o] using hit)
    · have eq : t=3*(t/3)+2 := by omega
      have same : a+d*t=(a+2*d)+(3*d)*(t/3) := calc
        _ = a+d*(3*(t/3)+2) := congrArg (fun t => a+d*t) eq
        _ = _ := by ring
      rw [same]
      exact ih2 ok2 (t/3) g (by simpa only [atTree,if_neg z,if_neg o] using hit)

private theorem checked0 :Good sub0=true := by decide +kernel
private theorem checked1 : Good sub1=true := by decide +kernel
private theorem checked2 : Good sub2=true := by decide +kernel
private theorem checked3 : Good sub3=true := by decide +kernel
private theorem checked4 : Good sub4=true := by decide +kernel
private theorem checked5 : Good sub5=true := by decide +kernel
private theorem checked6 : Good sub6=true := by decide +kernel
private theorem checked7 : Good sub7=true := by decide +kernel
private theorem checked8 : Good sub8=true := by decide +kernel
private theorem checked9 : Good sub9=true := by decide +kernel
private theorem checked10 : Good sub10=true := by decide +kernel
private theorem checked11 : Good sub11=true := by decide +kernel
private theorem checked12 : Good sub12=true := by decide +kernel
private theorem checked13 : Good sub13=true := by decide +kernel
private theorem checked14 : Good sub14=true := by decide +kernel
private theorem checked15 : Good sub15=true := by decide +kernel
private theorem checked16 : Good sub16=true := by decide +kernel
private theorem checked17 : Good sub17=true := by decide +kernel
private theorem checked18 : Good sub18=true := by decide +kernel
private theorem checked19 : Good sub19=true := by decide +kernel
private theorem checked20 : Good sub20=true := by decide +kernel
private theorem checked21 : Good sub21=true := by decide +kernel
private theorem checked22 : Good sub22=true := by decide +kernel
private theorem checked23 : Good sub23=true := by decide +kernel
private theorem checked24 : Good sub24=true := by decide +kernel
private theorem checked25 : Good sub25=true := by decide +kernel
private theorem checked26 : Good sub26=true := by decide +kernel

private theorem catalogue_good : Good catalogue=true := by
  change (((Good sub0 && (Good sub9 && Good sub18)) && ((Good sub3 && (Good sub12 && Good sub21)) && (Good sub6 && (Good sub15 && Good sub24)))) && (((Good sub1 && (Good sub10 && Good sub19)) && ((Good sub4 && (Good sub13 && Good sub22)) && (Good sub7 && (Good sub16 && Good sub25)))) && ((Good sub2 && (Good sub11 && Good sub20)) && ((Good sub5 && (Good sub14 && Good sub23)) && (Good sub8 && (Good sub17 && Good sub26))))))=true
  simp only [checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,Bool.true_and]


/-- Bounds on every physical ticket with the actual ordinary prefix offset. -/
theorem request_bounds {b g : ℕ} (one : b%576=82) (hit : g∈Row314OwnGradeReplay.requests b) :
    16*b<9*g ∧ (g%2304=2098 → 17260*b<g) := by
  have same : 82+576*(b/576)=b := by omega
  have facts := tree_bounds catalogue catalogue_good (b/576) g hit
  rw [same] at facts
  exact facts

/-- The lower bound persists through any number of intermediate own tickets. -/
theorem boundary_five_floor {b g : ℕ} (path : Row314OwnGradeReplay.Boundary b g)
    : b%576=82 → g%2304=2098 → 17260*b<g := by
  induction path with
  | direct edge _ =>
    intro one five
    exact (request_bounds one edge).2 five
  | @viaOwn b h g edge next rest ih =>
    intro one five
    have grows := (request_bounds one edge).1
    have larger : b≤h := by omega
    exact (Nat.mul_le_mul_left 17260 larger).trans_lt (ih next five)

/-- The actual chosen five terminal is far above the original caller. -/
theorem terminal_growth {b j c : ℕ} (path : Row314OwnGradeReplay.Boundary b (parent j))
    (one : b%576=82) (branch : j%8=7) (term : Row314CostedPointed.terminal j c) : 3835*b<c := by
  have five : parent j%2304=2098 := by unfold parent; omega
  have grows := boundary_five_floor path one five
  obtain ⟨z,picked,used,_⟩ := term
  obtain ⟨w,selected,hdr,physical,_⟩ := Row314CompFiveLocate.pick_spec (j/8)
  have eq : z=w := Option.some.inj (picked.symm.trans selected)
  subst w
  have address := physical.trans (Row314OwnTwoLift.compFive_parent branch).symm
  have floorBound := Row314FivePhysicalBounds.terminal_lower used hdr
  rw [address] at floorBound
  have scaled := Nat.mul_lt_mul_of_pos_left grows (by decide : 0<45545)
  omega

#print axioms request_bounds
#print axioms boundary_five_floor
#print axioms terminal_growth
end CollatzConjecture.Row314DirectOwnBounds

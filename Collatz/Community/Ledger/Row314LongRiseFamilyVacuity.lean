import Collatz.Community.Ledger.Row314ExceptionalOwnerExclusion
import Collatz.Community.Ledger.Row314GraphModularAvoid
import Collatz.Community.Ledger.Row314BatchPointed
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
import Collatz.Community.Ledger.Row314ResidualBuyerRank
import Collatz.Community.Ledger.Row314Ray40ThreeGates

/-! 8ab0 family, R2 side: no value 82+576q with 2^29 | 104+729q is `Row314BatchPointed.Discounted`.
Companion-five graph audit against the single 2-adic target ray (B mod 2^35); every root pullback
projects onto a physical caller class on which `Keep` fails. -/
namespace CollatzConjecture.ShieldInv8ab0R2
open Row314GraphModularAvoid (Ray In disjoint disjoint_sound pull pull_sound)
open Row314EnvelopeFootprintBatch (Node)
open Row314EnvelopePaths (Edge Claim)
open Row314CheckedSegments (Segment ofList append)
open Row314CompFiveData
open Row314CompFiveGraph
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314CommonRank (parent)
open Row314BatchPointed (Discounted)
open Row314TwoFamilyIndependentPointed (Keep)
set_option maxRecDepth 50000
set_option maxHeartbeats 28000000

def target : Ray := (23330686546,34359738368)

def bad : ℕ → List Ray
  | 160 => [(121268566,134217728)]
  | 216 => [(36343636,134217728)]
  | 231 => [(81082878,134217728)]
  | 240 => [(62855779,134217728)]
  | 412 => [(199578575,268435456)]
  | 591 => [(83159747,134217728)]
  | 646 => [(9230614,134217728)]
  | 770 => [(57914301,134217728)]
  | 861 => [(107992795,134217728)]
  | 863 => [(1427191,2097152)]
  | 870 => [(30113373,134217728)]
  | 1060 => [(231043385,268435456)]
  | 1457 => [(211148594,268435456)]
  | 1462 => [(73696882,268435456)]
  | 1753 => [(115501206,134217728)]
  | 1766 => [(51579443,134217728)]
  | 2179 => [(29097046,134217728)]
  | 2200 => [(10973018,268435456)]
  | 2205 => [(449740,2097152)]
  | 2589 => [(28885539,134217728)]
  | 2601 => [(9699015,134217728)]
  | 2602 => [(99177500,134217728)]
  | 2640 => [(100798065,268435456)]
  | 2643 => [(135801029,268435456)]
  | 2734 => [(225408822,268435456)]
  | 2796 => [(41039688,268435456)]
  | 2819 => [(1666606,2097152)]
  | 2831 => [(3480452,67108864)]
  | 2864 => [(388448,268435456)]
  | 2887 => [(132445822,268435456)]
  | 2995 => [(199264902,268435456)]
  | 3082 => [(400190,2097152)]
  | 3198 => [(121576906,134217728)]
  | 3246 => [(17410366,134217728)]
  | 3273 => [(99729837,134217728)]
  | 3476 => [(107595022,134217728)]
  | 3760 => [(87360447,134217728)]
  | 3821 => [(57935128,134217728)]
  | 3842 => [(122905876,134217728)]
  | 3843 => [(1660208,2097152)]
  | 3921 => [(245705680,268435456)]
  | 4009 => [(57750929,67108864)]
  | 4111 => [(2326944,33554432)]
  | 4236 => [(13447174,134217728)]
  | 4385 => [(727842,2097152)]
  | 4386 => [(1349220,2097152)]
  | 4555 => [(39525177,134217728)]
  | 4778 => [(1328832,268435456)]
  | _ => []

def owners : List Ray :=
  [(90526500025138,100192997081088), (54260757936946,200385994162176), (121056089324338,200385994162176), (93843176536882,200385994162176), (32180675357067058,43283374739030016), (372470512660786,601157982486528), (3968995371335218,57711166318706688), (778190303310130,1803473947459584), (1451091419509042,1803473947459584), (19177064980786,28179280429056), (404631227773234,1803473947459584), (2069675559903538,2404631929946112), (1891458973935154,2404631929946112), (1980519415785010,7213895789838336), (43441658048818,200385994162176), (24573943986994,601157982486528), (2014375665970,9393093476352), (388132911915058,1803473947459584), (43441658048818,601157982486528), (444213646373170,601157982486528), (1354416349319218,3606947894919168), (304124775349042,601157982486528), (6057604233847090,7213895789838336), (367631560106290,2404631929946112), (7464689164594,9393093476352), (10392575000626,200385994162176), (93952026307378,64925062108545024), (21355979826509362,43283374739030016), (5355016303698226,7213895789838336), (5377335058738,28179280429056), (207948299730994,1603087953297408), (446687547535666,601157982486528), (160638507924274,200385994162176), (7043136267911986,10820843684757504), (259490051465266,601157982486528), (1651477413671218,1803473947459584), (22308096139570,28179280429056), (733673229887026,801543976648704), (1551990158753842,1803473947459584), (62533983930418,901736973729792), (120459143397682,1202315964973056), (1086662730034,3131031158784), (2014375665970,3131031158784), (177032320823602,601157982486528), (35710863874354,7213895789838336)]

def specials : List (Ray × Ray) :=
  [((32180675357067058,43283374739030016),(387980750350,521838526464))]

def footTargets : List Ray := owners ++ specials.map (fun x => (65170 + 147456 * x.2.1, 147456 * x.2.2))

/-! ### `Keep` fails on every owner class -/

private def clearGate (g : Gate) : Bool := owners.all (disjoint g.form.constant g.form.slope)
private def clearFoot (g : Gate) : Bool := footTargets.all (disjoint g.form.constant g.form.slope)

private theorem incompatible {b : ℕ} {r : Ray} {g : Gate} (h : In r b)
    (ok : disjoint g.form.constant g.form.slope r = true)
    (eq : b % g.form.slope = g.form.constant % g.form.slope) : False := by
  have a : Nat.ModEq g.form.slope b g.form.constant := eq
  have t : Nat.ModEq r.2 b r.1 := h
  exact (of_decide_eq_true ok)
    ((a.of_dvd (Nat.gcd_dvd_right r.2 g.form.slope)).symm.trans
      (t.of_dvd (Nat.gcd_dvd_left r.2 g.form.slope)))

private theorem footCheck {gs : List Gate} (book : Row314FootRank.CompanionBook gs) :
    gs.all clearFoot = true := by
  cases book <;> decide +kernel

private theorem cheapCheck {gs : List Gate} (book : Row314JointCheap.Known gs) :
    gs.all clearGate = true := by
  cases book <;> decide +kernel

private theorem interiorCheck {rs : List Row314FootInterior.Receipt}
    (path : Row314JointInterior.PathData rs) :
    rs.all (fun r => clearGate r.gate) = true := by
  cases path <;> decide +kernel

theorem off_foot {b : ℕ} {r : Ray} (mem : r ∈ footTargets) (h : In r b) :
    ¬ Row314FootRank.Foot b := by
  rintro ⟨gs,book,g,gm,eq⟩
  exact incompatible h (List.all_eq_true.mp (List.all_eq_true.mp (footCheck book) g gm) r mem) eq

theorem off_low {b : ℕ} {r : Ray} (mem : r ∈ owners) (h : In r b) :
    ¬ Row314LocalizedFootprints.LowDonors b := by
  intro hit
  rcases Row314LocalizedFootprints.lowDonors_subset hit with
    ⟨gs,book,g,gm,eq⟩ | ⟨rs,path,x,xm,eq⟩
  · exact incompatible h (List.all_eq_true.mp (List.all_eq_true.mp (cheapCheck book) g gm) r mem) eq
  · exact incompatible (g := x.gate) h
      (List.all_eq_true.mp (List.all_eq_true.mp (interiorCheck path) x xm) r mem) eq

private def ok127 (p : Ray) : Bool :=
  disjoint 36658 82944 p || specials.any (fun x => decide (x.1 = p) && pull 36658 82944 p [x.2])

private def ok1007 (p : Ray) : Bool := disjoint 290098 497664 p

private theorem owners_ok : owners.all (fun p => ok127 p && ok1007 p) = true := by decide +kernel

theorem not_keep {b : ℕ} {p : Ray} (mem : p ∈ owners) (hp : In p b) : ¬ Keep b := by
  have ok := List.all_eq_true.mp owners_ok p mem
  obtain ⟨o127, o1007⟩ := Bool.and_eq_true_iff.mp ok
  have memF : p ∈ footTargets := List.mem_append_left _ mem
  rintro ((foot | low | dead) | ⟨t,eq,ft⟩ | ⟨t,eq,_⟩)
  · exact off_foot memF hp foot
  · exact off_low mem hp low
  · exact dead
  · have eq' : b = 36658 + 82944 * t := by
      change b = 82 + 288 * (127 + 288 * t) at eq
      omega
    rw [eq'] at hp
    rcases Bool.or_eq_true_iff.mp o127 with dis | sp
    · exact disjoint_sound dis t hp
    · obtain ⟨x, xm, xok⟩ := List.any_eq_true.mp sp
      obtain ⟨-, xp⟩ := Bool.and_eq_true_iff.mp xok
      obtain ⟨r, hr, inr⟩ := pull_sound xp hp
      rw [List.mem_singleton] at hr
      subst hr
      have memE : ((65170 + 147456 * x.2.1, 147456 * x.2.2) : Ray) ∈ footTargets :=
        List.mem_append_right _ (List.mem_map.mpr ⟨x, xm, rfl⟩)
      have hE : In (65170 + 147456 * x.2.1, 147456 * x.2.2) (65170 + 147456 * t) :=
        (Nat.ModEq.mul_left' 147456 inr).add_left 65170
      have e : 82 + 288 * (226 + 512 * t) = 65170 + 147456 * t := by omega
      have ft' : Row314FootRank.Foot (65170 + 147456 * t) := by
        change Row314FootRank.Foot (82 + 288 * (226 + 512 * t)) at ft
        rwa [e] at ft
      exact off_foot memE hE ft'
  · have eq' : b = 290098 + 497664 * t := by
      change b = 82 + 288 * (1007 + 1728 * t) at eq
      omega
    rw [eq'] at hp
    exact disjoint_sound o1007 t hp

/-! ### Graph audit -/

def projects (f : Form) (r : Ray) : Bool :=
  let a := value f (r.1 % r.2)
  let d := f.slope * r.2
  disjoint a d (2098,2304) || owners.any (fun p => decide (In p a ∧ p.2 ∣ d))

def ownerCheck (i : ℕ) : Bool :=
  (bad i).all fun r =>
    match header i with
    | none => false
    | some q => projects q.form r

def edgeCheck (i : ℕ) (n : Node) (e : Edge) : Bool :=
  match e.prior with
  | none => pull e.gate.form.constant e.gate.form.slope target (bad i)
  | some _ => Row314GraphModularAvoid.edge header (0,1) bad i n e

def nodeCheck (i : ℕ) (n : Node) : Bool :=
  n.edges.all (edgeCheck i n) && ownerCheck i

def chunk : ℕ → List Node → Bool
  | _, [] => true
  | start, n::ns => nodeCheck start n && chunk (start+1) ns

def Checks {start count : ℕ} (segment : Segment header start count) : Prop :=
  ∀ k n, segment.get k = some n → nodeCheck (start+k) n = true

theorem get_checked {start : ℕ} {ns : List Node} (ok : chunk start ns = true)
    {k : ℕ} {n : Node} (hit : ns[k]? = some n) : nodeCheck (start+k) n=true := by
  induction ns generalizing start k with
  | nil => simp at hit
  | cons a rest ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases k with
    | zero =>
      have eq : a=n := Option.some.inj hit
      simpa only [Nat.add_zero,eq] using head
    | succ k =>
      have next := ih tail (show rest[k]?=some n from hit)
      simpa only [Nat.add_assoc,Nat.add_comm 1 k] using next

theorem ofList_checks {start : ℕ} {ns : List Node}
    {ok : Row314EnvelopeFootprintBatch.check header start ns=true}
    (audit : chunk start ns=true) : Checks (ofList ok) := by
  intro k n hit
  exact get_checked audit (show ns[k]?=some n from hit)

theorem append_checks {start a b : ℕ}
    {left : Segment header start a} {right : Segment header (start+a) b}
    (lo : Checks left) (hi : Checks right) : Checks (append left right) := by
  intro k n hit
  change (if k<a then left.get k else right.get (k-a))=some n at hit
  split at hit
  · exact lo _ _ hit
  · have eq : start+a+(k-a)=start+k := by omega
    exact eq ▸ hi _ _ hit

theorem part0_audit : Checks part0 := by
  unfold part0
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part1_audit : Checks part1 := by
  unfold part1
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part2_audit : Checks part2 := by
  unfold part2
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part3_audit : Checks part3 := by
  unfold part3
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part4_audit : Checks part4 := by
  unfold part4
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part5_audit : Checks part5 := by
  unfold part5
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part6_audit : Checks part6 := by
  unfold part6
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part7_audit : Checks part7 := by
  unfold part7
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part8_audit : Checks part8 := by
  unfold part8
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part9_audit : Checks part9 := by
  unfold part9
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part10_audit : Checks part10 := by
  unfold part10
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part11_audit : Checks part11 := by
  unfold part11
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part12_audit : Checks part12 := by
  unfold part12
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part13_audit : Checks part13 := by
  unfold part13
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part14_audit : Checks part14 := by
  unfold part14
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part15_audit : Checks part15 := by
  unfold part15
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part16_audit : Checks part16 := by
  unfold part16
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part17_audit : Checks part17 := by
  unfold part17
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part18_audit : Checks part18 := by
  unfold part18
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part19_audit : Checks part19 := by
  unfold part19
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part20_audit : Checks part20 := by
  unfold part20
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part21_audit : Checks part21 := by
  unfold part21
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part22_audit : Checks part22 := by
  unfold part22
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part23_audit : Checks part23 := by
  unfold part23
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part24_audit : Checks part24 := by
  unfold part24
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part25_audit : Checks part25 := by
  unfold part25
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem audit : ∀ i n, book.get i=some n → nodeCheck i n=true := by
  have assembled : Checks book := (append_checks (append_checks (append_checks (append_checks part0_audit (append_checks part1_audit part2_audit)) (append_checks part3_audit (append_checks part4_audit part5_audit))) (append_checks (append_checks part6_audit (append_checks part7_audit part8_audit)) (append_checks (append_checks part9_audit part10_audit) (append_checks part11_audit part12_audit)))) (append_checks (append_checks (append_checks part13_audit (append_checks part14_audit part15_audit)) (append_checks part16_audit (append_checks part17_audit part18_audit))) (append_checks (append_checks part19_audit (append_checks part20_audit part21_audit)) (append_checks (append_checks part22_audit part23_audit) (append_checks part24_audit part25_audit)))))
  change ∀ i n, book.get i=some n → nodeCheck (0+i) n=true at assembled
  simpa only [Nat.zero_add] using assembled

theorem backward {i u c : ℕ} (term : Used i u c) : In target c → ∃ r ∈ bad i, In r u := by
  induction term with
  | primitive hit mem bare =>
    intro inside
    have eok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (audit _ _ hit)).1 _ mem
    simp only [edgeCheck,bare] at eok
    exact pull_sound eok inside
  | via hit mem ref dep member index _ ih =>
    intro tgt
    obtain ⟨r,hr,pulled⟩ := ih tgt
    have eok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (audit _ _ hit)).1 _ mem
    simp only [edgeCheck,ref,Row314GraphModularAvoid.edge] at eok
    split at eok
    · rename_i empty
      have z := List.isEmpty_iff.mp (List.all_eq_true.mp empty _ member)
      rw [z] at hr
      contradiction
    · simp only [dep] at eok
      have child := List.all_eq_true.mp eok _ member
      simp only [index,eq_self,true_and,ite_true] at child
      exact pull_sound (List.all_eq_true.mp child _ hr) pulled

theorem project {f : Form} {r : Ray} {u : ℕ} (ok : projects f r = true)
    (phase : In r u) (five : In (2098,2304) (value f u)) :
    ∃ p ∈ owners, In p (value f u) := by
  let a := value f (r.1 % r.2)
  let d := f.slope * r.2
  have splitValue : value f u = a + d * (u / r.2) := by
    have e : u = r.1 % r.2 + r.2 * (u / r.2) := by
      rw [← (show u % r.2 = r.1 % r.2 from phase), Nat.mod_add_div]
    change f.constant + f.slope * u = f.constant + f.slope * (r.1 % r.2) +
      f.slope * r.2 * (u / r.2)
    rw [Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, ← e]
  rw [splitValue] at five ⊢
  rcases Bool.or_eq_true_iff.mp ok with miss|contained
  · exact (disjoint_sound miss _ five).elim
  obtain ⟨p,mem,yes⟩ := List.any_eq_true.mp contained
  obtain ⟨seed,step⟩ : In p a ∧ p.2 ∣ d := of_decide_eq_true yes
  have zero : Nat.ModEq p.2 (d * (u / r.2)) 0 :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left step _)
  have same : Nat.ModEq p.2 (a + d * (u / r.2)) a := by
    simpa only [Nat.add_zero] using zero.add_left a
  exact ⟨p,mem,same.trans (show Nat.ModEq p.2 a p.1 from seed)⟩

theorem physical {i u c : ℕ} {q : Claim}
    (tgt : In target c) (term : Used i u c) (hdr : header i = some q)
    (five : In (2098,2304) (value q.form u)) :
    ∃ p ∈ owners, In p (value q.form u) := by
  obtain ⟨r,mem,phase⟩ := backward term tgt
  have checked : ownerCheck i = true := by
    cases term with
    | primitive hit _ _ => exact (Bool.and_eq_true_iff.mp (audit _ _ hit)).2
    | via hit _ _ _ _ _ _ => exact (Bool.and_eq_true_iff.mp (audit _ _ hit)).2
  have ok := List.all_eq_true.mp checked r mem
  simp only [hdr] at ok
  exact project ok phase five

theorem discounted_owner {c : ℕ} (tgt : In target c) (discount : Discounted c) :
    ∃ b, Keep b ∧ ∃ p ∈ owners, In p b := by
  obtain ⟨_,h,_,res,five,⟨⟨i,d,z⟩,chosen,used,_⟩,_⟩ := discount
  obtain ⟨_,selected,hdr,addr,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [chosen] at selected
  cases Option.some.inj selected
  have phys : value d.form z = parent h := addr.trans (by unfold parent; omega)
  have held : Keep (parent h) := by
    rcases res.1 with ⟨even,_⟩ | ⟨_,held⟩
    · omega
    · exact held
  have idx : In (2098,2304) (value d.form z) := by
    rw [phys]
    change (82 + 288*h) % 2304 = 2098 % 2304
    omega
  obtain ⟨p, mem, owned⟩ := physical tgt used hdr idx
  exact ⟨parent h, held, p, mem, by rw [← phys]; exact owned⟩

theorem not_discounted {c : ℕ} (tgt : In target c) : ¬ Discounted c := by
  intro discount
  obtain ⟨b, keep, p, mem, inside⟩ := discounted_owner tgt discount
  exact not_keep mem inside keep

theorem family_cofactor {q : ℕ} (hq : (104 + 729 * q) % 536870912 = 0) :
    q % 536870912 = 40504664 := by
  have a : Nat.ModEq 536870912 (104 + 729 * q) (104 + 729 * 40504664) := by
    unfold Nat.ModEq; rw [hq]
  have b : Nat.ModEq 536870912 (729 * q) (729 * 40504664) := Nat.ModEq.add_left_cancel' 104 a
  exact Nat.ModEq.cancel_left_of_coprime (by decide) b

theorem family_mod {q : ℕ} (hq : (104 + 729 * q) % 536870912 = 0) :
    (82 + 576 * q) % 34359738368 = 23330686546 := by
  have h := family_cofactor hq
  omega

/-- R2 side for the 8ab0 family: no family value is `Row314BatchPointed.Discounted`. -/
theorem family_not_discounted {q : ℕ} (hq : (104 + 729 * q) % 536870912 = 0) :
    ¬ Discounted (82 + 576 * q) := by
  apply not_discounted
  show (82 + 576 * q) % 34359738368 = 23330686546 % 34359738368
  rw [family_mod hq]

end CollatzConjecture.ShieldInv8ab0R2


/-! 8ab0 family, Shield side: no value 82+576q with 2^29 | 104+729q is a head `Shield` node
(`Row314TwoFamilyIndependentFootprints.Shield = Row314CarrySixShield.Shield CheapSix`).
Only the 2-adic class B mod 2^35 is used: no DirectImages ray and no Transition gate meets it;
exactly seven CarrySix (book, gate) pairs meet it, and their companion-six sources lie on seven
explicit rays on which no SixDonor ticket, Book gate or SixImages ray lands. -/
namespace CollatzConjecture.ShieldInv8ab0Shield
open ThreeHeightSixGateCertificates (Form Gate value)
set_option maxRecDepth 400000
set_option maxHeartbeats 40000000

abbrev Ray := Row314GraphModularAvoid.Ray
abbrev In := Row314GraphModularAvoid.In
abbrev disjoint := Row314GraphModularAvoid.disjoint
abbrev pull := Row314GraphModularAvoid.pull

def tgt : Ray := (23330686546,34359738368)
def sources : List Ray := [(102989809696690,150289495621632), (326904873726898,450868486864896), (491612331673522,601157982486528), (7816466403354034,12173449145352192), (3758650021569970,12173449145352192), (92946974041522,4057816381784064), (10972545811408306,12173449145352192)]
def tRays : List Ray := [(91976209,134217728), (97315359,134217728), (439039932,536870912), (86180041,134217728), (41440798,134217728), (3074345,134217728), (120977229,134217728)]
def directRays : List Ray := [(169400530,143327232), (217176274,143327232), (301156498,254803968), (386091154,254803968), (5086988434,4831838208), (5144340754,2579890176), (23149533394,11609505792), (41154726034,20639121408), (94931992018,77309411328), (136744552594,77309411328), (154156157074,77309411328), (161728380370,154618822656), (173067324562,97844723712), (200822465746,173946175488), (280554874066,173946175488), (357017716882,309237645312), (498764220562,309237645312), (1112012375698,660451885056), (1387729143442,1174136684544), (1451960903314,1391569403904), (1471344879250,1391569403904), (1625963701906,1391569403904), (1761198548626,1391569403904), (1779108038290,1174136684544), (1779342873490,1391569403904), (2089820169874,1391569403904), (2225055016594,1391569403904), (2379673839250,1391569403904), (2399057815186,1391569403904), (5004055690642,2972033482752), (6005282197906,4696546738176), (6244781145490,5283615080448), (6728384849554,4174708211712), (7346860140178,4174708211712), (7482094986898,4174708211712), (8005986172306,5283615080448), (8100570277522,4174708211712), (8896099005586,5283615080448), (11101833147538,9393093476352), (14232864306322,9393093476352), (27023769890578,21134460321792), (189640977565330,95105071448064), (853384399043986,427972821516288), (1517127820522642,760840571584512)]
def sixRays : List Ray := [(123919282,63700992), (146867122,75497472), (363106738,339738624), (610846642,362797056), (1601921458,1207959552), (2316852658,1811939328), (3604323250,2717908992), (3672876466,2717908992), (4593941938,3623878656), (6107508658,3057647616), (6436764082,4831838208), (7422300082,5804752896), (10042519474,6879707136), (14119604146,9663676416)]

def clean (a s : ℕ) : Bool := sources.all (disjoint a s)

def bookOK (f : Form) (gs : List Gate) : Bool := gs.all (fun g =>
  (disjoint g.form.constant g.form.slope tgt ||
    tRays.any (fun x => pull g.form.constant g.form.slope tgt [x] &&
      decide ((f.constant + f.slope * x.1, f.slope * x.2) ∈ sources))) &&
  clean g.form.constant g.form.slope)

private theorem book_ok {f : Form} {gs : List Gate} (h : Row314CarrySix.Book f gs) :
    bookOK f gs = true := by
  cases h <;> decide +kernel

private theorem used_ok {rs : List Row314FootOne.Ticket} (h : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all (fun r => clean r.gate.form.constant r.gate.form.slope) = true := by
  cases h <;> decide +kernel

private theorem registered_ok {f : Form} {rs : List Row314FootInterior.Receipt}
    (h : Row314ConditionalInterior.Registered f rs) :
    rs.all (fun r => disjoint r.gate.form.constant r.gate.form.slope tgt) = true := by
  cases h <;> decide +kernel

private theorem direct_ok : directRays.all (fun p => disjoint p.1 p.2 tgt) = true := by
  decide +kernel

private theorem six_ok : sixRays.all (fun p => clean p.1 p.2) = true := by
  decide +kernel

private theorem direct_mem {x : ℕ} (h : Row314RepriceLower.DirectImages x) :
    ∃ a s, (a,s) ∈ directRays ∧ ∃ t, x = a+s*t := by
  cases h <;> exact ⟨_,_,by decide +kernel,_,rfl⟩

private theorem six_mem {x : ℕ} (h : Row314TwoFamilyLower.SixImages x) :
    ∃ a s, (a,s) ∈ sixRays ∧ ∃ t, x = a+s*t := by
  cases h <;> exact ⟨_,_,by decide +kernel,_,rfl⟩

theorem clean_sound {a s : ℕ} (h : clean a s = true) {src : Ray} (mem : src ∈ sources)
    (t : ℕ) (hit : In src (a + s*t)) : False :=
  Row314GraphModularAvoid.disjoint_sound (List.all_eq_true.1 h src mem) t hit

/-- A point on one of the seven source rays is never CheapSix. -/
theorem source_clean {src : Ray} (mem : src ∈ sources) {b : ℕ} (hb : In src b) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  rintro (⟨_,rs,used,r,mr,t,e⟩ | ⟨_,a,f,gs,book,g,mg,t',_,e⟩ | six)
  · rw [e] at hb
    exact clean_sound (List.all_eq_true.1 (used_ok used) r mr) mem t hb
  · have ok := List.all_eq_true.1 (book_ok book) g mg
    rw [e] at hb
    exact clean_sound (Bool.and_eq_true_iff.mp ok).2 mem t' hb
  · obtain ⟨a,s',ms,t,e⟩ := six_mem six
    rw [e] at hb
    exact clean_sound (List.all_eq_true.1 six_ok (a,s') ms) mem t hb

theorem not_direct {c : ℕ} (hc : In tgt c) : ¬Row314RepriceLower.DirectImages c := by
  intro h
  obtain ⟨a,s,ms,t,e⟩ := direct_mem h
  rw [e] at hc
  exact Row314GraphModularAvoid.disjoint_sound (List.all_eq_true.1 direct_ok (a,s) ms) t hc

theorem not_transition {b c : ℕ} (hc : In tgt c) : ¬Row314ConditionalInterior.Transition b c := by
  rintro ⟨_,f,rs,reg,r,mr,t,_,e⟩
  rw [e] at hc
  exact Row314GraphModularAvoid.disjoint_sound (List.all_eq_true.1 (registered_ok reg) r mr) t hc

/-- Every companion-six source of an edge into the family class fails CheapSix. -/
theorem edge_source_not_cheap {b c : ℕ} (hc : In tgt c) (edge : Row314CarrySix.Edge b c) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix b := by
  intro cheap
  obtain ⟨f,gs,book,g,mg,t,hb,hc'⟩ := edge
  have ok := List.all_eq_true.1 (book_ok book) g mg
  obtain ⟨meet, -⟩ := Bool.and_eq_true_iff.mp ok
  change b = f.constant + f.slope * t at hb
  change c = g.form.constant + g.form.slope * t at hc'
  rw [hc'] at hc
  rcases Bool.or_eq_true_iff.mp meet with av | sp
  · exact Row314GraphModularAvoid.disjoint_sound av t hc
  · obtain ⟨x, -, xok⟩ := List.any_eq_true.1 sp
    obtain ⟨xp, xs⟩ := Bool.and_eq_true_iff.mp xok
    obtain ⟨r, hr, inr⟩ := Row314GraphModularAvoid.pull_sound xp hc
    rw [List.mem_singleton] at hr
    rw [hr] at inr
    have hsrc : In (f.constant + f.slope * x.1, f.slope * x.2) b := by
      rw [hb]
      exact (Nat.ModEq.mul_left' f.slope inr).add_left f.constant
    exact source_clean (of_decide_eq_true xs) hsrc cheap

/-- The family class is never a head Shield node. -/
theorem not_shield {c : ℕ} (hc : In tgt c) : ¬Row314TwoFamilyIndependentFootprints.Shield c := by
  intro h
  cases h with
  | seed _ src =>
    rcases src with dir | ⟨b,cheap,edge⟩
    · exact not_direct hc dir
    · exact edge_source_not_cheap hc edge cheap
  | next _ step => exact not_transition hc step

theorem family_cofactor {q : ℕ} (hq : (104 + 729 * q) % 536870912 = 0) :
    q % 536870912 = 40504664 := by
  have a : Nat.ModEq 536870912 (104 + 729 * q) (104 + 729 * 40504664) := by
    unfold Nat.ModEq; rw [hq]
  have b : Nat.ModEq 536870912 (729 * q) (729 * 40504664) := Nat.ModEq.add_left_cancel' 104 a
  exact Nat.ModEq.cancel_left_of_coprime (by decide) b

theorem family_mod {q : ℕ} (hq : (104 + 729 * q) % 536870912 = 0) :
    (82 + 576 * q) % 34359738368 = 23330686546 := by
  have h := family_cofactor hq
  omega

/-- Shield side for the 8ab0 family. -/
theorem family_not_shield {q : ℕ} (hq : (104 + 729 * q) % 536870912 = 0) :
    ¬Row314TwoFamilyIndependentFootprints.Shield (82 + 576 * q) := by
  apply not_shield
  show (82 + 576 * q) % 34359738368 = 23330686546 % 34359738368
  rw [family_mod hq]

end CollatzConjecture.ShieldInv8ab0Shield

/-! ### Stage C: the 8ab0 family meets no head Callback -/
namespace CollatzConjecture.ShieldInv8ab0
open ThreeHeightSixGateCertificates (value)
open private Callback callback_subset from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

theorem family_dvd {k c q : ℕ} (hk : 2100 ≤ k) (eq : 2^(64*k)*c = 104+729*q) :
    (104 + 729*q) % 536870912 = 0 := by
  have h1 : 2^29 ∣ 2^(64*k) := Nat.pow_dvd_pow 2 (by omega)
  have h2 : 2^29 ∣ 104 + 729*q := by
    rw [← eq]
    exact dvd_mul_of_dvd_left h1 c
  have h3 : (2:ℕ)^29 = 536870912 := by norm_num
  rw [h3] at h2
  obtain ⟨m, hm⟩ := h2
  omega

/-- Public form: the even height `h = 2q` with `parent h = 82+576q` is no `Row314BatchPointed.Callback`. -/
theorem family_not_batch_callback {q : ℕ} (hq : (104 + 729 * q) % 536870912 = 0) :
    ¬Row314BatchPointed.Callback (2*q) := by
  have e : 82 + 288 * (2*q) = 82 + 576*q := by omega
  rintro (⟨res, _⟩ | disc)
  · rcases res.1 with ⟨_, shield⟩ | ⟨odd, _⟩
    · change Row314TwoFamilyIndependentFootprints.Shield (82 + 288 * (2*q)) at shield
      rw [e] at shield
      exact ShieldInv8ab0Shield.family_not_shield hq shield
    · omega
  · change Row314BatchPointed.Discounted (82 + 288 * (2*q)) at disc
    rw [e] at disc
    exact ShieldInv8ab0R2.family_not_discounted hq disc

/-- Head form (the Callback of `Row314CrossedFloorBatchCriterion`, used by `Row314ResidualBuyerRank.Source`). -/
theorem family_not_head_callback {q : ℕ} (hq : (104 + 729 * q) % 536870912 = 0) :
    ¬Callback (2*q) :=
  fun hit => family_not_batch_callback hq (callback_subset hit)

theorem family_not_source {q h : ℕ} (hq : (104 + 729 * q) % 536870912 = 0)
    (e : Row314CommonRank.parent h = 82 + 576*q) : ¬Row314ResidualBuyerRank.Source h := by
  intro src
  change 82 + 288 * h = 82 + 576 * q at e
  have hh : h = 2*q := by omega
  subst hh
  exact family_not_head_callback hq src.callback

theorem family_not_live {q : ℕ} (hq : (104 + 729 * q) % 536870912 = 0) :
    ¬Row314ResidualBuyerRank.Live (82 + 576*q) := by
  rintro ⟨h, e, src⟩
  exact family_not_source hq e src

/-- The family statement of think-8ab060069587, at the head rank. -/
theorem family_head (k : ℕ) (hk : 2100 ≤ k) (c q : ℕ) (_hc0 : 0 < c) (_hc1 : c < 2^(41*k+10))
    (eq : 2^(64*k)*c = 104+729*q) :
    ¬Callback (2*q) ∧ ¬Row314BatchPointed.Callback (2*q) ∧
      ¬Row314ResidualBuyerRank.Live (82+576*q) ∧
      ∀ h, Row314CommonRank.parent h = 82+576*q → ¬Row314ResidualBuyerRank.Source h := by
  have hq := family_dvd hk eq
  exact ⟨family_not_head_callback hq, family_not_batch_callback hq, family_not_live hq,
    fun h e => family_not_source hq e⟩

/-- Corollary: the `Row314Ray40ThreeGates.Remaining` obligation at any `h` with `parent h = B`
holds vacuously (its `Source h` hypothesis is false). -/
theorem ray40_remaining_at (k : ℕ) (hk : 2100 ≤ k) (c q : ℕ) (hc0 : 0 < c) (hc1 : c < 2^(41*k+10))
    (eq : 2^(64*k)*c = 104+729*q) (P : ℕ → Prop) (h : ℕ)
    (e : Row314CommonRank.parent h = 82+576*q) :
    Row314ResidualBuyerRank.Source h → ¬Row314ResidualBuyerRank.Purchased (Row314CommonRank.parent h) →
      (∀ t, Row314CommonRank.parent h = value Row314Ray40Expanded.caller t → ¬Row314Ray40ThreeGates.Funded t) →
      Row314CommonRank.Below Row314ResidualBuyerRank.rank P (Row314CommonRank.parent h) →
      ThreeLowPairRank.Q P (Row314CommonRank.parent h) :=
  fun src => ((family_head k hk c q hc0 hc1 eq).2.2.2 h e src).elim

end CollatzConjecture.ShieldInv8ab0

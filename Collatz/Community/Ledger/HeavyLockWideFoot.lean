import Collatz.Community.Ledger.HeavyLockShieldElementary
namespace CollatzConjecture.HeavyLockWideFoot
open ThreeHeightSixGateCertificates (Form Gate value)
open HeavyLockOwnerCover (apart apart_sound)
open Row314FootRank (Foot CompanionBook)
set_option maxRecDepth 40000
set_option maxHeartbeats 80000000

def refs0 : List (ℕ×ℕ) := [(236603026,679477248),(1064713618,3057647616),(1892824210,5435817984),(44363026,127401984),(354904210,1019215872),(28882,82944),(51346,147456)]
private theorem foot0 {x : ℕ×ℕ} {b : ℕ} (h : x∈refs0) (eqn : b%x.2=x.1) : Foot b := by
  simp only [refs0, List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change b%679477248=916080274%679477248
    simpa only [show 916080274%679477248=236603026 by decide +kernel] using eqn
  · refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change b%3057647616=4122361234%3057647616
    simpa only [show 4122361234%3057647616=1064713618 by decide +kernel] using eqn
  · refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change b%5435817984=7328642194%5435817984
    simpa only [show 7328642194%5435817984=1892824210 by decide +kernel] using eqn
  · refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change b%127401984=171765010%127401984
    simpa only [show 171765010%127401984=44363026 by decide +kernel] using eqn
  · refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change b%1019215872=1374120082%1019215872
    simpa only [show 1374120082%1019215872=354904210 by decide +kernel] using eqn
  · refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[1]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change b%82944=111826%82944
    simpa only [show 111826%82944=28882 by decide +kernel] using eqn
  · refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change b%147456=198802%147456
    simpa only [show 198802%147456=51346 by decide +kernel] using eqn
def refs := refs0
private theorem foot {x : ℕ×ℕ} {b : ℕ} (h : x∈refs) (eqn : b%x.2=x.1) : Foot b := by
  exact foot0 h eqn
def check (gs : List Gate) := gs.all (fun g=>apart g.form.constant g.form.slope 82 576 ||
  refs.any (fun x=>decide (g.form.constant%x.2=x.1 ∧ g.form.slope%x.2=0)))
theorem wide {gs : List Gate} (reg : Row314WideSix.Chosen gs) {g : Gate} (member : g∈gs)
    (t : ℕ) (row : value g.form t%576=82) : Foot (value g.form t) := by
  have all : check gs=true := by cases reg <;> decide +kernel
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all g member) with h|h
  · have one : value g.form t%g.form.slope=g.form.constant%g.form.slope := by simp [value,Nat.add_mod]
    have two : value g.form t%576=82%576 := row
    rw [apart_sound one two] at h
    contradiction
  · obtain ⟨x,h,ok⟩:=List.any_eq_true.mp h
    obtain ⟨ha,hm⟩:=of_decide_eq_true ok
    apply foot h
    simp [value,Nat.add_mod,Nat.mul_mod,ha,hm]
    rw [←ha,Nat.mod_mod]
theorem edge {a b : ℕ} (e : Row314CarrySix.Edge a b) (row : b%576=82) : Foot b := by
  obtain ⟨f,gs,reg,g,member,t,_,rfl⟩:=e
  rcases HeavyLockShieldFlat.book_class reg with ⟨comp,_⟩|w
  · exact Row314FootRank.in_foot comp member t
  · exact wide w member t row
def Plain (R : ℕ→Prop) (b : ℕ) := Row314RepriceLower.DirectImages b ∨
  (b%576=82 ∧ ∃ a, R a ∧ Row314CarrySix.Edge a b)
theorem plain {R : ℕ→Prop} {b : ℕ} : HeavyLockShieldFlat.Elementary R b ↔ Plain R b := by
  constructor
  · rintro (d|⟨row,_,a,ra,e⟩)
    · exact Or.inl d
    · exact Or.inr ⟨row,a,ra,e⟩
  · rintro (d|⟨row,a,ra,e⟩)
    · exact Or.inl d
    · exact Or.inr ⟨row,edge e row,a,ra,e⟩
theorem exact {R : ℕ→Prop} {b : ℕ} : Row314CarrySixShield.Shield R b ↔ Plain R b ∨
    (HeavyLockShieldReuse.Prior R (HeavyLockShieldFlat.predecessor b) ∧
     Row314ConditionalInterior.Transition (HeavyLockShieldFlat.predecessor b) b) := by
  rw [HeavyLockShieldSources.nonrecursive,plain]
#print axioms wide
#print axioms edge
#print axioms exact
end CollatzConjecture.HeavyLockWideFoot

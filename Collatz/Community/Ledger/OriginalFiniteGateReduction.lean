import Collatz.Community.Ledger.OriginalSinglePairReduction
import Collatz.Community.Ledger.OriginalTwoDonorBridges
import Collatz.Community.Ledger.OneFamilyChainEndToEnd

/-! # Finite certificates for the original ranked comparison

A certificate records its actual gate labels in crossing order. Consecutive
crossings are joined by ordinary meetings at independent clocks. Every
certificate has a duplicate-free sublist with the same endpoints. For the
paper's rank, failure to connect the endpoints gives one invariant which
satisfies every earlier original comparison and separates those endpoints.
-/
namespace CollatzConjecture.OriginalFiniteGateReduction

open OriginalParentReturnWords (Meet)
open OriginalSinglePairReduction (Invariant Q upper)
open OneFamilyChainEndToEnd (V)
open private refl sym trans of_meet from Collatz.Community.Ledger.OriginalSinglePairReduction

/-- Labels distinguish the allowed comparisons, including parallel ones.
The physical specialization assigns the pair (c, 9c−1) to label c. -/
abbrev Endpoints := ℕ → ℕ × ℕ

def original : Endpoints := fun c => (c,upper c)

def Equation (G : Endpoints) (P : ℕ → Prop) (c : ℕ) := P (G c).1 ↔ P (G c).2

/-- A gate may be entered at either arm. -/
def tip (G : Endpoints) (side : Bool) (c : ℕ) := if side then (G c).2 else (G c).1

/-- The intermediate meetings have separate ordinary clocks. Only crossing
an original comparison contributes a label to the list. -/
inductive Chain (G : Endpoints) : List ℕ → ℕ → ℕ → Prop
  | done {x y} : Meet x y → Chain G [] x y
  | cross {cs x y c} (side : Bool) :
      Meet x (tip G side c) → Chain G cs (tip G (!side) c) y → Chain G (c::cs) x y

def Allowed (A : ℕ → Prop) (cs : List ℕ) := ∀ c ∈ cs, A c

def Linked (G : Endpoints) (A : ℕ → Prop) (x y : ℕ) := ∃ cs, Allowed A cs ∧ Chain G cs x y

def Forces (G : Endpoints) (A : ℕ → Prop) (x y : ℕ) := ∀ P : ℕ → Prop, Invariant P →
  (∀ c, A c → Equation G P c) → (P x ↔ P y)

variable {G : Endpoints}

private theorem Chain.pre {l x y z} (p : Chain G l x y) (m : Meet z x) : Chain G l z y := by
  cases p with
  | done h => exact .done (trans m h)
  | cross side h tail => exact .cross side (trans m h) tail

private theorem Chain.append {l x y} (p : Chain G l x y) {r z} (q : Chain G r y z) :
    Chain G (l++r) x z := by
  induction p with
  | done h => exact q.pre h
  | cross side h _ ih => exact .cross side h (ih q)

private theorem Chain.agree {l x y} (p : Chain G l x y) {P : ℕ → Prop}
    (inv : Invariant P) (ok : ∀ c ∈ l, Equation G P c) : P x ↔ P y := by
  induction p with
  | done h => exact of_meet inv h
  | @cross cs x y c side h tail ih =>
    have gate := ok c (by simp)
    have next := ih (fun d hd => ok d (by simp [hd]))
    cases side
    · exact (of_meet inv h).trans (gate.trans next)
    · exact (of_meet inv h).trans (gate.symm.trans next)

private theorem Linked.compose {A x y z} (p : Linked G A x y) (q : Linked G A y z) : Linked G A x z := by
  obtain ⟨l,al,lp⟩ := p
  obtain ⟨r,ar,rp⟩ := q
  exact ⟨l++r,fun c h => (List.mem_append.mp h).elim (al c) (ar c),lp.append rp⟩

private theorem ordinary {A x y} (m : Meet x y) : Linked G A x y :=
  ⟨[],by simp [Allowed],.done m⟩

private theorem gate {A c} (ok : A c) (side : Bool) : Linked G A (tip G side c) (tip G (!side) c) :=
  ⟨[c],by simpa [Allowed] using ok,.cross side (refl _) (.done (refl _))⟩

/-- The orbit component enlarged by all allowed gates is a single invariant
which honors all those gates, even when their set is infinite. -/
theorem component (G : Endpoints) (A : ℕ → Prop) (x : ℕ) :
    Invariant (Linked G A x) ∧ (∀ c, A c → Equation G (Linked G A x) c) ∧ Linked G A x x := by
  refine ⟨?_,?_,ordinary (refl x)⟩
  · intro y
    have step : Meet y (shortcutStep y) := ⟨1,0,rfl⟩
    exact ⟨fun p => p.compose (ordinary step),fun p => p.compose (ordinary (sym step))⟩
  · intro c ok
    exact ⟨fun p => p.compose (gate ok false),fun p => p.compose (gate ok true)⟩

/-- Logical implication for all ordinary invariants is equivalent to an
actual finite alternating chain. -/
theorem forces_iff (G : Endpoints) (A : ℕ → Prop) (x y : ℕ) : Forces G A x y ↔ Linked G A x y := by
  constructor
  · intro all
    obtain ⟨inv,ok,base⟩ := component G A x
    exact (all _ inv ok).mp base
  · rintro ⟨l,approved,p⟩ P hp agree
    exact p.agree hp (fun c hc => agree c (approved c hc))

/-- Failure has a single separating invariant; the forward implication
takes the actual enlarged component of x. -/
theorem cut_iff (G : Endpoints) (A : ℕ → Prop) (x y : ℕ) : ¬Linked G A x y ↔
    ∃ P : ℕ → Prop, Invariant P ∧ (∀ c, A c → Equation G P c) ∧ P x ∧ ¬P y := by
  constructor
  · intro separated
    obtain ⟨hp,ok,base⟩ := component G A x
    exact ⟨Linked G A x,hp,ok,base,separated⟩
  · rintro ⟨P,hp,ok,left,right⟩ linked
    exact right (((forces_iff G A x y).mpr linked P hp ok).mp left)

private theorem after_gate {l x y} (p : Chain G l x y) {c : ℕ} (one : l.Nodup) (mem : c ∈ l) :
    ∃ side s, s.Sublist l ∧ s.Nodup ∧ c ∉ s ∧ Chain G s (tip G (!side) c) y := by
  induction p with
  | done _ => simp at mem
  | @cross cs x y d side _ tail ih =>
    obtain ⟨fresh,short⟩ := List.nodup_cons.mp one
    rcases List.mem_cons.mp mem with eq|later
    · subst d
      exact ⟨side,cs,List.sublist_cons_self _ _,short,fresh,tail⟩
    · obtain ⟨side',s,sub,nd,miss,q⟩ := ih short later
      exact ⟨side',s,sub.cons _,nd,miss,q⟩

/-- Crossings can be deleted without reordering the ones retained. The
resulting certificate never crosses the same gate twice. -/
theorem Chain.trim {l x y} (p : Chain G l x y) :
    ∃ s, s.Sublist l ∧ s.Nodup ∧ Chain G s x y := by
  induction p with
  | done m => exact ⟨[],.refl _,by simp,.done m⟩
  | @cross cs x y c side head tail ih =>
    obtain ⟨r,sub,nd,short⟩ := ih
    by_cases earlier : c ∈ r
    · obtain ⟨side',s,ss,sn,miss,q⟩ := after_gate short nd earlier
      have kept := ss.trans sub
      by_cases equal : side=side'
      · subst side'
        exact ⟨c::s,kept.cons_cons c,List.nodup_cons.mpr ⟨miss,sn⟩,.cross side head q⟩
      · have opposite : (!side')=side := by cases side <;> cases side' <;> simp_all
        rw [opposite] at q
        exact ⟨s,kept.cons c,sn,q.pre head⟩
    · exact ⟨c::r,sub.cons_cons c,List.nodup_cons.mpr ⟨earlier,nd⟩,.cross side head short⟩

/-- Every shortest allowed certificate has distinct labels. -/
theorem Chain.shortest_nodup {A l x y} (p : Chain G l x y) (approved : Allowed A l)
    (least : ∀ s, Allowed A s → Chain G s x y → l.length ≤ s.length) : l.Nodup := by
  obtain ⟨s,sub,nd,q⟩ := p.trim
  have eq := sub.eq_of_length_le (least s (fun c hc => approved c (sub.subset hc)) q)
  exact eq ▸ nd

/-- Every connected pair has an actual shortest certificate. -/
theorem Linked.shortest {A x y} (h : Linked G A x y) :
    ∃ l, Allowed A l ∧ Chain G l x y ∧ l.Nodup ∧
      ∀ s, Allowed A s → Chain G s x y → l.length ≤ s.length := by
  classical
  let Good := fun n => ∃ l : List ℕ, l.length=n ∧ Allowed A l ∧ Chain G l x y
  obtain ⟨w,av,p⟩ := h
  have ex : ∃ n, Good n := ⟨w.length,w,rfl,av,p⟩
  obtain ⟨l,eq,approved,q⟩ := Nat.find_spec ex
  have least (s : List ℕ) (ok : Allowed A s) (sp : Chain G s x y) : l.length ≤ s.length := by
    rw [eq]
    exact Nat.find_min' ex (show Good s.length from ⟨s,rfl,ok,sp⟩)
  exact ⟨l,approved,q,q.shortest_nodup approved least,least⟩

/-- Duplicate entries in the allowed list contribute only once to the bound. -/
theorem finite_iff (G : Endpoints) (gates : List ℕ) (x y : ℕ) : Forces G (· ∈ gates) x y ↔
    ∃ l, Allowed (· ∈ gates) l ∧ Chain G l x y ∧ l.Nodup ∧ l.length ≤ gates.toFinset.card := by
  rw [forces_iff]
  constructor
  · intro linked
    obtain ⟨l,ok,p,nd,_⟩ := linked.shortest
    have incl : l.toFinset ⊆ gates.toFinset :=
      fun _ hc => List.mem_toFinset.mpr (ok _ (List.mem_toFinset.mp hc))
    exact ⟨l,ok,p,nd,(List.toFinset_card_of_nodup nd).symm.trans_le (Finset.card_le_card incl)⟩
  · rintro ⟨l,ok,p,_,_⟩
    exact ⟨l,ok,p⟩

/-- With one allowed original gate, the finite certificate is precisely the
direct meeting or the old two-arm correspondence. -/
theorem single_gate (B C : ℕ) : Linked original (·=C) B (upper B) ↔
    Meet B (upper B) ∨ OriginalSinglePairReduction.Coupled B C := by
  rw [←forces_iff,←OriginalSinglePairReduction.one_child_iff]
  exact ⟨fun all P hp gate => all P hp (fun _ eq => eq ▸ gate),
    fun all P hp gates => all P hp (gates C rfl)⟩

/-- For two arbitrary pair hypotheses, the original four-way bridge is
exactly the connection recognized by the same general criterion. -/
theorem two_gates (a b c d : ℕ) :
    Linked (fun i => if i=0 then (a,b) else (c,d)) (fun i => i=0 ∨ i=1) a c ↔
      OriginalTwoDonorBridges.Bridge a b c d := by
  rw [←forces_iff,←OriginalTwoDonorBridges.two_comparisons]
  constructor
  · intro all P hp left right
    exact all P hp (fun i h => by rcases h with rfl|rfl;exact left;exact right)
  · intro all P hp ok
    exact all P hp (ok 0 (.inl rfl)) (ok 1 (.inr rfl))

def Earlier (W : ℕ → ℕ) (B c : ℕ) : Prop := 0<c ∧ c%9=1 ∧ W c<W B

private theorem below_iff {W B P} :
    (∀ c, Earlier W B c → Q P c) ↔ TriplingAgreementBelowWith W P B :=
  ⟨fun all c cp ad lt => all c ⟨cp,ad,lt⟩,fun all c h => all c h.1 h.2.1 h.2.2⟩

theorem ranked_iff (W : ℕ → ℕ) (B : ℕ) :
    (∀ P, Invariant P → TriplingAgreementBelowWith W P B → Q P B) ↔
      Linked original (Earlier W B) B (upper B) := by
  rw [←forces_iff]
  exact ⟨fun h P inv ok => h P inv (below_iff.mp ok),fun h P inv ok => h P inv (below_iff.mpr ok)⟩

/-- These are exactly the admission and strict-rank tests of the original
sparse induction, applied to the finite interval containing its earlier gates. -/
def paperGates (B : ℕ) : List ℕ := (List.range (V B)).filter fun c =>
  decide (0<c ∧ c%9=1 ∧ V c<V B)

theorem mem_paperGates {B c : ℕ} : c ∈ paperGates B ↔ Earlier V B c := by
  have rank : c≤V c := by
    unfold V TriplingOneFamilySparseRequests.rank
    split
    · exact le_rfl
    · exact Nat.le_mul_of_pos_left _ (by decide)
  simp only [paperGates,List.mem_filter,List.mem_range,decide_eq_true_eq,Earlier]
  exact ⟨And.right,fun h => ⟨rank.trans_lt h.2.2,h⟩⟩

/-- A complete criterion at the paper's original rank with an explicit
finite budget, for every parent, in particular every sparse parent. -/
theorem paper_iff (B : ℕ) :
    (∀ P, Invariant P → TriplingAgreementBelowWith V P B → Q P B) ↔
      ∃ l, Allowed (· ∈ paperGates B) l ∧ Chain original l B (upper B) ∧ l.Nodup ∧
        l.length ≤ (paperGates B).toFinset.card := by
  rw [ranked_iff,←finite_iff,forces_iff]
  have eq : Earlier V B=(· ∈ paperGates B) := funext fun c => propext mem_paperGates.symm
  rw [eq]

/-- When the arms are unlinked, their enlarged ordinary component
separates them while satisfying the literal earlier-rank callback. -/
theorem paper_cut {B : ℕ} (missing : ¬Linked original (Earlier V B) B (upper B)) :
    ∃ P : ℕ → Prop, Invariant P ∧ TriplingAgreementBelowWith V P B ∧ P B ∧ ¬P (upper B) := by
  obtain ⟨P,hp,ok,pos,neg⟩ := (cut_iff original _ _ _).mp missing
  exact ⟨P,hp,below_iff.mp ok,pos,neg⟩

/-- Absence of a certificate within the finite crossing budget is
equivalent to the existence of one invariant separating the original arms.
Ordinary meetings inside the certificates still have unbounded clocks. -/
theorem paper_cut_iff (B : ℕ) :
    (¬∃ l, Allowed (· ∈ paperGates B) l ∧ Chain original l B (upper B) ∧ l.Nodup ∧
      l.length ≤ (paperGates B).toFinset.card) ↔
    ∃ P : ℕ → Prop, Invariant P ∧ TriplingAgreementBelowWith V P B ∧ P B ∧ ¬P (upper B) := by
  rw [←paper_iff,ranked_iff]
  constructor
  · exact paper_cut
  · rintro ⟨P,hp,below,yes,no⟩ linked
    exact no (((ranked_iff V B).mpr linked P hp below).mp yes)

#print axioms Chain.trim
#print axioms Linked.shortest
#print axioms paper_iff
#print axioms paper_cut_iff
end CollatzConjecture.OriginalFiniteGateReduction

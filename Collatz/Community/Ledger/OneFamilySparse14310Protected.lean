import Collatz.Community.Ledger.OneFamilySparseFourShellsPaths

namespace CollatzConjecture.OneFamilySparse14310Protected
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseSourceTransport
open private replay result keepsAt keeps move iter from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

structure Phase where
  valuation : ℕ
  u : ℕ
  h : ℕ
  rawAddress : ℕ
  common : ℕ × ℕ
  rawCommon : ℕ × ℕ

def rawBase (c : Phase) := 10+144*c.rawAddress
def rawStep (c : Phase) := 144*2^(17+c.h)
def buyer (c : Phase) := 534757258+1528823808*c.u
def stride (c : Phase) := 1528823808*2^c.h
def source (c : Phase) := 183387+524288*c.u
def sourceStep (c : Phase) := 524288*2^c.h
def taxable (c : Phase) (k : ℕ) : Bool :=
  match replay k (9*buyer c-1) (9*stride c) with
  | some (x,d) => decide (buyer c<196609*x ∧ stride c≤196609*d)
  | none => false

def Valid (c : Phase) : Prop :=
  replay (21+c.h) (rawBase c) (rawStep c)=some c.rawCommon ∧
  replay (21+c.h) (9*rawBase c-1) (9*rawStep c)=some c.rawCommon ∧
  replay (21+c.h) (buyer c) (stride c)=some c.common ∧
  replay (21+c.h) (9*buyer c-1) (9*stride c)=some c.common ∧
  replay (19+c.h) (source c) (sourceStep c)=some c.common ∧
  (List.range (19+c.h+1)).all (keepsAt (source c) (sourceStep c))=true ∧
  (List.range (21+c.h+1)).all (taxable c)=true
instance (c : Phase) : Decidable (Valid c) := by unfold Valid; infer_instance

private theorem upper (a d j : ℕ) (pos : 0<a) :
    (9*a-1)+(9*d)*j = 9*(a+d*j)-1 := by
  rw [Nat.mul_add, Nat.mul_assoc]; omega

theorem original_of_valid (c : Phase) (ok : Valid c) (j : ℕ)
    {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    Q P (rawBase c+rawStep c*j) := by
  have pos : 0<rawBase c := by unfold rawBase; omega
  apply move inv (h:=21+c.h) (k:=21+c.h)
  rw [← upper _ _ _ pos, result _ _ _ _ _ _ ok.1, result _ _ _ _ _ _ ok.2.1]

theorem prefix_bounds (c : Phase) (ok : Valid c) (j : ℕ) :
    (∀ k≤19+c.h, source c+sourceStep c*j≤walk k (source c+sourceStep c*j)) ∧
    (∀ k≤21+c.h, buyer c+stride c*j < 196609*walk k (9*(buyer c+stride c*j)-1)) := by
  rcases ok with ⟨_,_,_,_,_,sourceBound,wallet⟩
  refine ⟨keeps _ _ _ _ sourceBound, ?_⟩
  intro k hk
  have h := List.all_eq_true.mp wallet k (List.mem_range.mpr (by omega))
  have pos : 0<buyer c := by unfold buyer; omega
  cases eq : replay k (9*buyer c-1) (9*stride c) with
  | none => simp [taxable,eq] at h
  | some xy =>
    rcases xy with ⟨x,d⟩
    have b : buyer c<196609*x ∧ stride c≤196609*d := by simpa [taxable,eq] using h
    rw [← upper _ _ _ pos, iter, result _ _ _ _ _ _ eq, Nat.mul_add, ←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le b.1 (Nat.mul_le_mul_right j b.2)

theorem original_issuer (c : Phase) (ok : Valid c) (j : ℕ)
    {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (P (buyer c+stride c*j) ↔ P (source c+sourceStep c*j)) ∧
    (P (9*(buyer c+stride c*j)-1) ↔ P (source c+sourceStep c*j)) := by
  have pos : 0<buyer c := by unfold buyer; omega
  constructor
  · apply move inv (h:=21+c.h) (k:=19+c.h)
    rw [result _ _ _ _ _ _ ok.2.2.1, result _ _ _ _ _ _ ok.2.2.2.2.1]
  · apply move inv (h:=21+c.h) (k:=19+c.h)
    rw [←upper _ _ _ pos, result _ _ _ _ _ _ ok.2.2.2.1, result _ _ _ _ _ _ ok.2.2.2.2.1]

def phases : List Phase := [
  ⟨1,110251622,29,44623045372472,(126845192206298,617673396283947),(4835632446506,7625597484987)⟩,
  ⟨2,793038224,30,116041784535608,(456197758593713,617673396283947),(6287506979480,7625597484987)⟩,
  ⟨3,502403836,30,126650057534008,(289009403348210,617673396283947),(6862296403691,7625597484987)⟩,
  ⟨4,296991689060,40,126691918556998200,(364881755833063553,1350851717672992089),(14660940140065604,16677181699666569)⟩,
  ⟨5,4472862612,33,199834827008568,(2894656985059175,5559060566555523),(12181135734089,68630377364883)⟩,
  ⟨6,428093313076,39,5366360865548856,(350634816819067709,450283905890997363),(414001126069760,5559060566555523)⟩,
  ⟨8,8671002379957620,58,16500711813695898954296,(7198981179515849350694,239299329230617529590083),(1290355766414181953408,2954312706550833698643)⟩,
  ⟨9,2358890769821812,52,251522974483214281272,(1547406863677837775744,2954312706550833698643),(15541015836664746818,36472996377170786403)⟩]

theorem verified : phases.all (fun c => decide (Valid c)) = true := by decide +kernel
theorem original (c : Phase) (mem : c∈phases) (j : ℕ)
    {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    Q P (rawBase c+rawStep c*j) :=
  original_of_valid c (of_decide_eq_true (List.all_eq_true.mp verified c mem)) j inv

#print axioms verified
#print axioms original
#print axioms prefix_bounds
#print axioms original_issuer
end CollatzConjecture.OneFamilySparse14310Protected

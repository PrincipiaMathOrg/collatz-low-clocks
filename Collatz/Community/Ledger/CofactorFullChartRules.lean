import Collatz.Community.Ledger.CofactorFullChartData
import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy

namespace CollatzConjecture.CofactorFullChart
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport FullHorizonOccupancy
open private affine_modEq_iff from Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy

def parentSource (z : ℕ) := 745471+53747712*z
def helper (z : ℕ) := 4188538+301989888*z
def sourceBase (e : Entry) := source e.ray e.start
def sourceStep (e : Entry) := e.ray.sourceStride*e.stride

def Shape (e : Entry) := 0 < e.ray.parentStride ∧ e.residue < e.period ∧
    e.period=e.ray.parentStride/Nat.gcd e.ray.parentStride 301989888 ∧
    parent e.ray e.start=helper e.residue ∧ e.ray.parentStride*e.stride=301989888*e.period ∧
    0 < sourceBase e
instance (e : Entry) : Decidable (Shape e) := by unfold Shape;infer_instance

def prefixOK (y j : ℕ) := (List.range (j+1)).all fun i => decide (2^i ≤ shortcutSlope i y)
def Sync (e : Entry) (j : ℕ) := shortcutStep^[j] (sourceBase e)=parentSource e.residue ∧
    2^j ∣ sourceStep e ∧ shortcutSlope j (sourceBase e)*(sourceStep e/2^j)=53747712*e.period ∧
    prefixOK (sourceBase e) j=true
instance (e : Entry) (j : ℕ) : Decidable (Sync e j) := by unfold Sync;infer_instance

def Drop (e : Entry) (j : ℕ) := 2^j ∣ sourceStep e ∧ shortcutStep^[j] (sourceBase e) < sourceBase e ∧
    shortcutSlope j (sourceBase e)*(sourceStep e/2^j) ≤ sourceStep e ∧ j ≤ (sourceBase e).log2+1
instance (e : Entry) (j : ℕ) : Decidable (Drop e j) := by unfold Drop;infer_instance

theorem parent_coord (e : Entry) (sh : Shape e) (t : ℕ) :
    parent e.ray (e.start+e.stride*t)=helper (e.residue+e.period*t) := by
  have a:=sh.2.2.2.1
  have b:=sh.2.2.2.2.1
  calc
    _ = parent e.ray e.start+(e.ray.parentStride*e.stride)*t := by unfold parent;ring
    _ = _ := by rw [a,b];unfold helper;ring

theorem source_coord (e : Entry) (t : ℕ) :
    source e.ray (e.start+e.stride*t)=sourceBase e+sourceStep e*t := by
  unfold sourceBase sourceStep source;ring

theorem coords_at (e : Entry) (sh : Shape e) {k z : ℕ} (hit : parent e.ray k=helper z) :
    ∃ t, z=e.residue+e.period*t ∧ k=e.start+e.stride*t := by
  have modP : Nat.ModEq e.ray.parentStride (helper z) (helper e.residue) := by
    rw [← hit,← sh.2.2.2.1]
    simp [Nat.ModEq,parent]
  have phase := (affine_modEq_iff (C:=4188538) (D:=301989888) sh.1).1 modP
  change z%_ = e.residue%_ at phase
  rw [← sh.2.2.1,Nat.mod_eq_of_lt sh.2.1] at phase
  have hz := Nat.mod_add_div z e.period
  rw [phase] at hz
  refine ⟨z/e.period,hz.symm,?_⟩
  have phys := parent_coord e sh (z/e.period)
  rw [hz] at phys
  exact Nat.eq_of_mul_eq_mul_left sh.1 (Nat.add_left_cancel (hit.trans phys.symm))

private theorem lifted (y s j t : ℕ) (div : 2^j ∣ s) :
    shortcutStep^[j] (y+s*t)=shortcutStep^[j] y + (shortcutSlope j y*(s/2^j))*t := by
  have h := Nat.mul_div_cancel' div
  have eq : y+s*t=y+2^j*((s/2^j)*t) := by rw [← Nat.mul_assoc,h]
  rw [eq,shortcutIterate_add_pow,Nat.mul_assoc]

theorem sync_live (e : Entry) (sh : Shape e) (j : ℕ) (sync : Sync e j) (t : ℕ)
    (alive : Live (parentSource (e.residue+e.period*t))) :
    Live (sourceBase e+sourceStep e*t) := by
  obtain ⟨end0,div,grow,pass⟩ := sync
  let y := sourceBase e+sourceStep e*t
  let n := parentSource (e.residue+e.period*t)
  have endAt : shortcutStep^[j] y=n := by
    dsimp [y,n];rw [lifted _ _ _ _ div,end0,grow];unfold parentSource;ring
  have phase : Nat.ModEq (2^j) y (sourceBase e) := by
    obtain ⟨u,hu⟩ := div
    dsimp [y];rw [hu,Nat.mul_assoc]
    exact Nat.add_mul_mod_self_left _ _ _
  have good (i : ℕ) (small : i ≤ j) : y ≤ shortcutStep^[i] y := by
    apply prefix_no_drop (phase.of_dvd (pow_dvd_pow 2 small))
    exact of_decide_eq_true (List.all_eq_true.mp pass i (List.mem_range.mpr (by omega)))
  have le : y ≤ n := endAt ▸ good j le_rfl
  have yp : 0 < y := sh.2.2.2.2.2.trans_le (Nat.le_add_right ..)
  refine ⟨yp,?_⟩
  intro i hi
  change i ≤ y.log2+1 at hi
  by_cases small : i ≤ j
  · exact good i small
  obtain ⟨a,eq⟩ := Nat.exists_eq_add_of_le (show j ≤ i by omega)
  have lg := (Nat.le_log2 alive.1.ne').2 ((Nat.log2_self_le yp.ne').trans le)
  change y.log2 ≤ n.log2 at lg
  change y ≤ shortcutStep^[i] y
  rw [eq,add_comm j a,iterate_add_apply,endAt]
  apply le.trans (alive.2 a _)
  change a ≤ n.log2+1;omega

theorem drop_lifts (e : Entry) (sh : Shape e) (j : ℕ) (reject : Drop e j) (t : ℕ) :
    ¬Live (sourceBase e+sourceStep e*t) := by
  obtain ⟨div,drop,rate,fuel⟩ := reject
  intro live
  have cmp := Nat.mul_le_mul_right t rate
  have ly := (Nat.le_log2 live.1.ne').2 ((Nat.log2_self_le sh.2.2.2.2.2.ne').trans (Nat.le_add_right ..))
  have stay := live.2 j (by omega)
  rw [lifted _ _ _ _ div] at stay
  omega

theorem buys {e : Entry} (mem : e.ray ∈ paperRequests) (sh : Shape e)
    (sync : Sync e e.clock) (z : ℕ) (hit : inCell z (cell e)) (alive : Live (parentSource z)) :
    S (helper z) := by
  have eq := Nat.mod_add_div z e.period
  change z%e.period=e.residue at hit
  rw [hit] at eq
  let t := z/e.period
  have par := parent_coord e sh t
  change parent e.ray (e.start+e.stride*t)=helper (e.residue+e.period*(z/e.period)) at par
  rw [eq] at par
  have live := sync_live e sh e.clock sync t (by simpa only [t,eq] using alive)
  unfold S
  rw [← par]
  apply sparse_of_request mem sh.1
  · rw [par];unfold helper;omega
  · rw [source_coord]
    let x := sourceBase e+sourceStep e*t
    have sz : x.size=x.log2+1 :=
      Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le live.1.ne'))
    change drops x x.size x=false
    rw [sz];exact (live_iff_drops live.1).1 live
#print axioms buys
#print axioms coords_at
#print axioms drop_lifts
end CollatzConjecture.CofactorFullChart

namespace CollatzConjecture.CofactorFullChart
open Function FullHorizonOccupancy
def found (e : Entry) := (List.range 23).any fun j => decide (Sync e j)
def forcedOK (e : Entry) := (List.range 38).all fun j =>
  !decide (2^j ∣ sourceStep e) || decide (2^j ≤ shortcutSlope j (sourceBase e))

def Checked (e : Entry) : Prop := Shape e ∧ ¬ 2^38 ∣ sourceStep e ∧
  forcedOK e=isPossible e ∧ match e.kind with
  | .merge => e.clock ≤ 22 ∧ Sync e e.clock
  | .drop => Drop e e.clock ∧ found e=false
  | .openCase => found e=false

instance (e : Entry) : Decidable (Checked e) := by
  unfold Checked
  cases e.kind <;> infer_instance

def verifiedBatch (i : ℕ) := (entries i).all fun e => decide (Checked e)
set_option maxRecDepth 50000
set_option maxHeartbeats 64000000
private theorem b000 : ((List.range 12).all fun j => verifiedBatch (0+j))=true := by decide +kernel
private theorem b012 : ((List.range 12).all fun j => verifiedBatch (12+j))=true := by decide +kernel
private theorem b024 : ((List.range 12).all fun j => verifiedBatch (24+j))=true := by decide +kernel
private theorem b036 : ((List.range 12).all fun j => verifiedBatch (36+j))=true := by decide +kernel
private theorem b048 : ((List.range 12).all fun j => verifiedBatch (48+j))=true := by decide +kernel
private theorem b060 : ((List.range 12).all fun j => verifiedBatch (60+j))=true := by decide +kernel
private theorem b072 : ((List.range 12).all fun j => verifiedBatch (72+j))=true := by decide +kernel
private theorem b084 : ((List.range 12).all fun j => verifiedBatch (84+j))=true := by decide +kernel
private theorem b096 : ((List.range 12).all fun j => verifiedBatch (96+j))=true := by decide +kernel
private theorem b108 : ((List.range 12).all fun j => verifiedBatch (108+j))=true := by decide +kernel
private theorem b120 : ((List.range 12).all fun j => verifiedBatch (120+j))=true := by decide +kernel
private theorem b132 : ((List.range 12).all fun j => verifiedBatch (132+j))=true := by decide +kernel
private theorem b144 : ((List.range 12).all fun j => verifiedBatch (144+j))=true := by decide +kernel
private theorem b156 : ((List.range 12).all fun j => verifiedBatch (156+j))=true := by decide +kernel
private theorem b168 : ((List.range 12).all fun j => verifiedBatch (168+j))=true := by decide +kernel
private theorem b180 : ((List.range 12).all fun j => verifiedBatch (180+j))=true := by decide +kernel
private theorem b192 : ((List.range 12).all fun j => verifiedBatch (192+j))=true := by decide +kernel
private theorem b204 : ((List.range 12).all fun j => verifiedBatch (204+j))=true := by decide +kernel
private theorem b216 : ((List.range 12).all fun j => verifiedBatch (216+j))=true := by decide +kernel
private theorem b228 : ((List.range 12).all fun j => verifiedBatch (228+j))=true := by decide +kernel
private theorem b240 : ((List.range 12).all fun j => verifiedBatch (240+j))=true := by decide +kernel
private theorem b252 : ((List.range 12).all fun j => verifiedBatch (252+j))=true := by decide +kernel
private theorem b264 : ((List.range 12).all fun j => verifiedBatch (264+j))=true := by decide +kernel
private theorem b276 : ((List.range 12).all fun j => verifiedBatch (276+j))=true := by decide +kernel
private theorem b288 : ((List.range 8).all fun j => verifiedBatch (288+j))=true := by decide +kernel
private theorem batches (i : ℕ) (hi : i < 296) : verifiedBatch i=true := by
  by_cases h12 : i < 12
  · have e := List.all_eq_true.mp b000 (i-0) (List.mem_range.mpr (by omega))
    have add : 0+(i-0)=i := by omega
    rwa [add] at e
  by_cases h24 : i < 24
  · have e := List.all_eq_true.mp b012 (i-12) (List.mem_range.mpr (by omega))
    have add : 12+(i-12)=i := by omega
    rwa [add] at e
  by_cases h36 : i < 36
  · have e := List.all_eq_true.mp b024 (i-24) (List.mem_range.mpr (by omega))
    have add : 24+(i-24)=i := by omega
    rwa [add] at e
  by_cases h48 : i < 48
  · have e := List.all_eq_true.mp b036 (i-36) (List.mem_range.mpr (by omega))
    have add : 36+(i-36)=i := by omega
    rwa [add] at e
  by_cases h60 : i < 60
  · have e := List.all_eq_true.mp b048 (i-48) (List.mem_range.mpr (by omega))
    have add : 48+(i-48)=i := by omega
    rwa [add] at e
  by_cases h72 : i < 72
  · have e := List.all_eq_true.mp b060 (i-60) (List.mem_range.mpr (by omega))
    have add : 60+(i-60)=i := by omega
    rwa [add] at e
  by_cases h84 : i < 84
  · have e := List.all_eq_true.mp b072 (i-72) (List.mem_range.mpr (by omega))
    have add : 72+(i-72)=i := by omega
    rwa [add] at e
  by_cases h96 : i < 96
  · have e := List.all_eq_true.mp b084 (i-84) (List.mem_range.mpr (by omega))
    have add : 84+(i-84)=i := by omega
    rwa [add] at e
  by_cases h108 : i < 108
  · have e := List.all_eq_true.mp b096 (i-96) (List.mem_range.mpr (by omega))
    have add : 96+(i-96)=i := by omega
    rwa [add] at e
  by_cases h120 : i < 120
  · have e := List.all_eq_true.mp b108 (i-108) (List.mem_range.mpr (by omega))
    have add : 108+(i-108)=i := by omega
    rwa [add] at e
  by_cases h132 : i < 132
  · have e := List.all_eq_true.mp b120 (i-120) (List.mem_range.mpr (by omega))
    have add : 120+(i-120)=i := by omega
    rwa [add] at e
  by_cases h144 : i < 144
  · have e := List.all_eq_true.mp b132 (i-132) (List.mem_range.mpr (by omega))
    have add : 132+(i-132)=i := by omega
    rwa [add] at e
  by_cases h156 : i < 156
  · have e := List.all_eq_true.mp b144 (i-144) (List.mem_range.mpr (by omega))
    have add : 144+(i-144)=i := by omega
    rwa [add] at e
  by_cases h168 : i < 168
  · have e := List.all_eq_true.mp b156 (i-156) (List.mem_range.mpr (by omega))
    have add : 156+(i-156)=i := by omega
    rwa [add] at e
  by_cases h180 : i < 180
  · have e := List.all_eq_true.mp b168 (i-168) (List.mem_range.mpr (by omega))
    have add : 168+(i-168)=i := by omega
    rwa [add] at e
  by_cases h192 : i < 192
  · have e := List.all_eq_true.mp b180 (i-180) (List.mem_range.mpr (by omega))
    have add : 180+(i-180)=i := by omega
    rwa [add] at e
  by_cases h204 : i < 204
  · have e := List.all_eq_true.mp b192 (i-192) (List.mem_range.mpr (by omega))
    have add : 192+(i-192)=i := by omega
    rwa [add] at e
  by_cases h216 : i < 216
  · have e := List.all_eq_true.mp b204 (i-204) (List.mem_range.mpr (by omega))
    have add : 204+(i-204)=i := by omega
    rwa [add] at e
  by_cases h228 : i < 228
  · have e := List.all_eq_true.mp b216 (i-216) (List.mem_range.mpr (by omega))
    have add : 216+(i-216)=i := by omega
    rwa [add] at e
  by_cases h240 : i < 240
  · have e := List.all_eq_true.mp b228 (i-228) (List.mem_range.mpr (by omega))
    have add : 228+(i-228)=i := by omega
    rwa [add] at e
  by_cases h252 : i < 252
  · have e := List.all_eq_true.mp b240 (i-240) (List.mem_range.mpr (by omega))
    have add : 240+(i-240)=i := by omega
    rwa [add] at e
  by_cases h264 : i < 264
  · have e := List.all_eq_true.mp b252 (i-252) (List.mem_range.mpr (by omega))
    have add : 252+(i-252)=i := by omega
    rwa [add] at e
  by_cases h276 : i < 276
  · have e := List.all_eq_true.mp b264 (i-264) (List.mem_range.mpr (by omega))
    have add : 264+(i-264)=i := by omega
    rwa [add] at e
  by_cases h288 : i < 288
  · have e := List.all_eq_true.mp b276 (i-276) (List.mem_range.mpr (by omega))
    have add : 276+(i-276)=i := by omega
    rwa [add] at e
  have e := List.all_eq_true.mp b288 (i-288) (List.mem_range.mpr (by omega))
  have add : 288+(i-288)=i := by omega
  rwa [add] at e

theorem checked_entries {e : Entry} (mem : e ∈ certificates) : Checked e := by
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp mem
  exact of_decide_eq_true (List.all_eq_true.mp (batches i (List.mem_range.mp hi)) e he)

theorem merged_exact {e : Entry} (mem : e ∈ certificates) :
    e.kind=.merge ↔ ∃ j ≤ 22, Sync e j := by
  have v := (checked_entries mem).2.2.2
  cases h : e.kind with
  | merge =>
    have good : e.clock ≤ 22 ∧ Sync e e.clock := by simpa only [h] using v
    exact ⟨fun _ => ⟨_,good⟩, fun _ => rfl⟩
  | drop =>
    have bad : Drop e e.clock ∧ found e=false := by simpa only [h] using v
    constructor
    · intro eq;cases eq
    · rintro ⟨j,small,good⟩
      have yes : found e=true := List.any_eq_true.mpr ⟨j,List.mem_range.mpr (by omega),decide_eq_true good⟩
      rw [bad.2] at yes
      contradiction
  | openCase =>
    have bad : found e=false := by simpa only [h] using v
    constructor
    · intro eq;cases eq
    · rintro ⟨j,small,good⟩
      have yes : found e=true := List.any_eq_true.mpr ⟨j,List.mem_range.mpr (by omega),decide_eq_true good⟩
      rw [bad] at yes
      contradiction

theorem possible_exact {e : Entry} (mem : e ∈ certificates) :
    isPossible e=true ↔ ∀ j, 2^j ∣ sourceStep e → 2^j ≤ shortcutSlope j (sourceBase e) := by
  have v := checked_entries mem
  rw [← v.2.2.1]
  constructor
  · intro ok j div
    have lt : j < 38 := by
      by_contra! large
      exact v.2.1 ((pow_dvd_pow 2 large).trans div)
    have b := List.all_eq_true.mp ok j (List.mem_range.mpr lt)
    simpa [div] using b
  · intro h
    apply List.all_eq_true.mpr
    intro j _
    by_cases div : 2^j ∣ sourceStep e
    · simp [div,h j div]
    · simp [div]

#print axioms checked_entries
#print axioms merged_exact
#print axioms possible_exact
end CollatzConjecture.CofactorFullChart

namespace CollatzConjecture.CofactorFullChart

def containsCell (large small : ℕ × ℕ) := small.2 % large.2=0 ∧ small.1%large.2=large.1
instance (a b : ℕ × ℕ) : Decidable (containsCell a b) := by unfold containsCell;infer_instance
private theorem hit_of_contains {large small : ℕ × ℕ} {z : ℕ}
    (inclusion : containsCell large small) (hit : inCell z small) : inCell z large := by
  change z%small.2=small.1 at hit
  change z%large.2=large.1
  rw [← Nat.mod_mod_of_dvd z (Nat.dvd_of_mod_eq_zero inclusion.1),hit]
  exact inclusion.2

private def refOK (p : Entry → Bool) (c ref : ℕ × ℕ) := match (entries ref.1)[ref.2]? with
  | none => false
  | some e => decide (ref.1 < 296) && p e && (cell e == c)
private def refsOK (p : Entry → Bool) : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [],[] => true
  | c::cs,r::rs => refOK p c r && refsOK p cs rs
  | _,_ => false

private theorem ref_sound {p : Entry → Bool} {c r : ℕ × ℕ} (h : refOK p c r=true) :
    ∃ e ∈ certificates, p e=true ∧ cell e=c := by
  unfold refOK at h
  cases he:(entries r.1)[r.2]? with
  | none => simp [he] at h
  | some e =>
    simp only [he,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at h
    exact ⟨e,List.mem_flatMap.mpr ⟨r.1,List.mem_range.mpr h.1.1,List.mem_of_getElem? he⟩,h.1.2,h.2⟩

private theorem refs_sound (p : Entry → Bool) (cs rs : List (ℕ × ℕ)) (ok : refsOK p cs rs=true) :
    ∀ c ∈ cs, ∃ e ∈ certificates, p e=true ∧ cell e=c := by
  induction cs generalizing rs with
  | nil => simp
  | cons c cs ih =>
    cases rs with
    | nil => simp [refsOK] at ok
    | cons r rs =>
      obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
      intro x mem
      rcases List.mem_cons.mp mem with rfl|rest
      · exact ref_sound h
      · exact ih rs t x rest

set_option maxRecDepth 50000
set_option maxHeartbeats 32000000
private def paidRefs : List (ℕ × ℕ) := [(0,1),
(0,2),
(1,10),
(2,19),
(2,5),
(1,2),
(2,20),
(1,13),
(171,2),
(2,14),
(2,7),
(170,0),
(1,7),
(2,24),
(1,15),
(123,0),
(2,10),
(1,1),
(3,2),
(1,8),
(2,17),
(2,6),
(1,3),
(2,21),
(1,11),
(171,3),
(2,12),
(2,8),
(170,1),
(1,5),
(1,16),
(2,16),
(2,11),
(3,0),
(81,1),
(1,9),
(2,18),
(2,4),
(1,4),
(2,22),
(1,12),
(171,4),
(2,13),
(2,9),
(1,6),
(122,0),
(2,23),
(1,14),
(123,1),
(2,15),
(1,0),
(226,4),
(3,1),
(183,3),
(43,0),
(7,0),
(54,1),
(183,4),
(209,1),
(25,0),
(3,6),
(183,0),
(54,3),
(54,0),
(183,6),
(185,0),
(25,1),
(54,4),
(183,2),
(53,0),
(103,10),
(183,5),
(209,0),
(176,0),
(25,2),
(183,1),
(54,2),
(182,2),
(41,3),
(101,8),
(236,3),
(103,7),
(221,0),
(110,0),
(10,0),
(241,5),
(103,5),
(8,0),
(101,4),
(207,1),
(230,2),
(103,15),
(236,0),
(86,1),
(103,2),
(235,2),
(101,1),
(19,2),
(89,1),
(103,12),
(86,3),
(102,0),
(239,0),
(184,0),
(182,1),
(41,2),
(101,7),
(236,2),
(103,9),
(9,4),
(10,2),
(9,0),
(101,3),
(207,0),
(103,14),
(86,0),
(103,4),
(51,1),
(232,1),
(41,0),
(101,0),
(19,1),
(103,11),
(89,0),
(86,5),
(103,1),
(231,0),
(182,0),
(41,4),
(101,6),
(183,7),
(103,8),
(112,0),
(268,0),
(10,1),
(241,4),
(103,6),
(235,0),
(230,1),
(232,0),
(101,5),
(8,1),
(230,3),
(103,13),
(113,0),
(86,2),
(103,3),
(9,3),
(127,0),
(51,0),
(235,1),
(41,1),
(101,2),
(19,0),
(50,0),
(9,1),
(236,1),
(86,4),
(103,0),
(215,3),
(114,1),
(114,3),
(215,0),
(215,2),
(261,0),
(234,0),
(94,0),
(114,2),
(239,1),
(215,1),
(255,0),
(96,0),
(237,0),
(114,4),
(262,0),
(257,0),
(275,0),
(278,0),
(252,0),
(276,9),
(280,1),
(276,6),
(276,3),
(277,0),
(279,0),
(277,3),
(276,8),
(276,2),
(276,7),
(280,2),
(276,4),
(277,1),
(279,1),
(277,4),
(276,10),
(276,0),
(280,0),
(276,1),
(276,5),
(277,2),
(275,1),
(279,2),
(256,0),
(289,3),
(289,1),
(289,0),
(289,2),
(289,7),
(284,0),
(289,6),
(289,4)]
theorem paid_backed (c : ℕ × ℕ) (hc : c ∈ paidCells) : ∃ e ∈ certificates, isMerge e=true ∧ cell e=c :=
  refs_sound isMerge paidCells paidRefs (by decide +kernel) c hc
private def possibleRefs : List (ℕ × ℕ) := [(150,0),
(150,1),
(26,0),
(0,0),
(0,1),
(2,3),
(1,19),
(7,1),
(165,0),
(1,20),
(7,2),
(2,1),
(49,1),
(1,17),
(2,0),
(159,0),
(0,2),
(2,2),
(1,18),
(60,0),
(57,0),
(142,6),
(133,9),
(133,2),
(141,0),
(132,3),
(171,2),
(146,0),
(14,0),
(142,3),
(170,0),
(133,6),
(142,0),
(123,0),
(132,5),
(54,6),
(132,4),
(57,2),
(132,0),
(157,0),
(142,5),
(133,1),
(141,2),
(133,3),
(132,2),
(143,2),
(171,3),
(49,0),
(170,1),
(133,5),
(133,0),
(143,0),
(56,1),
(132,6),
(141,4),
(54,5),
(81,1),
(57,1),
(142,4),
(133,8),
(141,1),
(132,1),
(143,3),
(56,0),
(171,4),
(146,1),
(142,2),
(133,7),
(142,1),
(122,0),
(123,1),
(143,1),
(161,0),
(142,7),
(133,4),
(226,4),
(141,3),
(55,0),
(98,0),
(183,3),
(43,0),
(7,0),
(54,1),
(183,4),
(209,1),
(25,0),
(241,3),
(183,0),
(283,0),
(54,3),
(54,0),
(183,6),
(25,1),
(241,2),
(241,1),
(54,4),
(183,2),
(53,0),
(103,10),
(183,5),
(209,0),
(25,2),
(183,1),
(241,0),
(54,2),
(41,3),
(221,0),
(10,0),
(241,5),
(272,0),
(19,2),
(41,2),
(10,2),
(51,1),
(232,1),
(41,0),
(19,1),
(41,4),
(273,0),
(268,0),
(10,1),
(241,4),
(127,0),
(51,0),
(41,1),
(19,0),
(50,0),
(215,3),
(114,1),
(114,3),
(215,0),
(215,2),
(118,0),
(261,0),
(94,0),
(114,2),
(239,1),
(215,1),
(255,0),
(96,0),
(114,4),
(262,0),
(257,0),
(278,0),
(280,1),
(276,6),
(171,1),
(276,3),
(277,0),
(279,0),
(277,3),
(286,1),
(276,2),
(276,4),
(171,0),
(277,1),
(116,1),
(279,1),
(277,4),
(286,0),
(276,0),
(280,0),
(276,1),
(276,5),
(277,2),
(275,1),
(279,2),
(187,0),
(256,0),
(269,1),
(269,0),
(289,0)]
theorem possible_backed (c : ℕ × ℕ) (hc : c ∈ possibleCells) : ∃ e ∈ certificates, isPossible e=true ∧ cell e=c :=
  refs_sound isPossible possibleCells possibleRefs (by decide +kernel) c hc

private def listed (e : Entry) := (!isMerge e || paidCells.contains (cell e)) &&
    (!isPossible e || possibleCells.any (fun c => decide (containsCell c (cell e))))
private def batch (i : ℕ) := (entries i).all listed
private theorem linkBatch0 : (List.range 30).all (fun j => batch (0+j))=true := by decide +kernel
private theorem linkBatch30 : (List.range 30).all (fun j => batch (30+j))=true := by decide +kernel
private theorem linkBatch60 : (List.range 30).all (fun j => batch (60+j))=true := by decide +kernel
private theorem linkBatch90 : (List.range 30).all (fun j => batch (90+j))=true := by decide +kernel
private theorem linkBatch120 : (List.range 30).all (fun j => batch (120+j))=true := by decide +kernel
private theorem linkBatch150 : (List.range 30).all (fun j => batch (150+j))=true := by decide +kernel
private theorem linkBatch180 : (List.range 30).all (fun j => batch (180+j))=true := by decide +kernel
private theorem linkBatch210 : (List.range 30).all (fun j => batch (210+j))=true := by decide +kernel
private theorem linkBatch240 : (List.range 30).all (fun j => batch (240+j))=true := by decide +kernel
private theorem linkBatch270 : (List.range 26).all (fun j => batch (270+j))=true := by decide +kernel
private theorem allListed (i : ℕ) (hi : i < 296) : batch i=true := by
  by_cases h30 : i < 30
  · have h := List.all_eq_true.mp linkBatch0 (i-0) (List.mem_range.mpr (by omega))
    have q : 0+(i-0)=i := by omega
    rwa [q] at h
  by_cases h60 : i < 60
  · have h := List.all_eq_true.mp linkBatch30 (i-30) (List.mem_range.mpr (by omega))
    have q : 30+(i-30)=i := by omega
    rwa [q] at h
  by_cases h90 : i < 90
  · have h := List.all_eq_true.mp linkBatch60 (i-60) (List.mem_range.mpr (by omega))
    have q : 60+(i-60)=i := by omega
    rwa [q] at h
  by_cases h120 : i < 120
  · have h := List.all_eq_true.mp linkBatch90 (i-90) (List.mem_range.mpr (by omega))
    have q : 90+(i-90)=i := by omega
    rwa [q] at h
  by_cases h150 : i < 150
  · have h := List.all_eq_true.mp linkBatch120 (i-120) (List.mem_range.mpr (by omega))
    have q : 120+(i-120)=i := by omega
    rwa [q] at h
  by_cases h180 : i < 180
  · have h := List.all_eq_true.mp linkBatch150 (i-150) (List.mem_range.mpr (by omega))
    have q : 150+(i-150)=i := by omega
    rwa [q] at h
  by_cases h210 : i < 210
  · have h := List.all_eq_true.mp linkBatch180 (i-180) (List.mem_range.mpr (by omega))
    have q : 180+(i-180)=i := by omega
    rwa [q] at h
  by_cases h240 : i < 240
  · have h := List.all_eq_true.mp linkBatch210 (i-210) (List.mem_range.mpr (by omega))
    have q : 210+(i-210)=i := by omega
    rwa [q] at h
  by_cases h270 : i < 270
  · have h := List.all_eq_true.mp linkBatch240 (i-240) (List.mem_range.mpr (by omega))
    have q : 240+(i-240)=i := by omega
    rwa [q] at h
  have h := List.all_eq_true.mp linkBatch270 (i-270) (List.mem_range.mpr (by omega))
  have q : 270+(i-270)=i := by omega
  rwa [q] at h

private theorem listed_of_mem {e : Entry} (mem : e ∈ certificates) : listed e=true := by
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp mem
  exact List.all_eq_true.mp (allListed i (List.mem_range.mp hi)) e he

theorem paid_iff (z : ℕ) : Hits paidCells z ↔ ∃ e ∈ certificates, isMerge e=true ∧ inCell z (cell e) := by
  constructor
  · rintro ⟨c,hc,hit⟩
    obtain ⟨e,mem,typ,rfl⟩ := paid_backed c hc
    exact ⟨e,mem,typ,hit⟩
  · rintro ⟨e,mem,typ,hit⟩
    have h := (Bool.and_eq_true_iff.mp (listed_of_mem mem)).1
    simp only [typ,Bool.not_true,Bool.false_or,List.contains_iff_mem] at h
    exact ⟨cell e,h,hit⟩

theorem possible_iff (z : ℕ) : Hits possibleCells z ↔ ∃ e ∈ certificates, isPossible e=true ∧ inCell z (cell e) := by
  constructor
  · rintro ⟨c,hc,hit⟩
    obtain ⟨e,mem,typ,rfl⟩ := possible_backed c hc
    exact ⟨e,mem,typ,hit⟩
  · rintro ⟨e,mem,typ,hit⟩
    have h := (Bool.and_eq_true_iff.mp (listed_of_mem mem)).2
    simp only [typ,Bool.not_true,Bool.false_or,List.any_eq_true,decide_eq_true_eq] at h
    obtain ⟨c,hc,incl⟩ := h
    exact ⟨c,hc,hit_of_contains incl hit⟩
#print axioms paid_iff
#print axioms possible_iff
end CollatzConjecture.CofactorFullChart

namespace CollatzConjecture.CofactorFullChart
open Finset Classical

noncomputable def addresses (M : ℕ) (cs : List (ℕ × ℕ)) : Finset ℕ :=
  (range M).filter (Hits cs)
noncomputable def single (M : ℕ) (c : ℕ × ℕ) : Finset ℕ :=
  (range M).filter fun z => inCell z c
def apart (a b : ℕ × ℕ) : Prop := a.2 ∣ b.2 ∧ a.1 ≠ b.1 % a.2
instance (a b : ℕ × ℕ) : Decidable (apart a b) := by unfold apart;infer_instance
def soundCell (M : ℕ) (a : ℕ × ℕ) : Prop := a.1 < a.2 ∧ a.2 ∣ M
instance (M : ℕ) (a : ℕ × ℕ) : Decidable (soundCell M a) := by unfold soundCell;infer_instance
def mass (M : ℕ) (cs : List (ℕ × ℕ)) := (cs.map fun c => M/c.2).sum

private theorem single_card {M : ℕ} {c : ℕ × ℕ} (good : soundCell M c) :
    (single M c).card=M/c.2 := by
  obtain ⟨lt,dvd⟩ := good
  obtain ⟨s,q⟩ := dvd
  let f := fun k : ℕ => c.1+c.2*k
  have pos : 0 < c.2 := by omega
  have eq : single M c=(range s).image f := by
    ext z
    simp only [single,mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨small,hit⟩
      have h : z/c.2 < s := (Nat.div_lt_iff_lt_mul pos).mpr (by simpa [q,Nat.mul_comm] using small)
      refine ⟨z/c.2,h,?_⟩
      have e := Nat.mod_add_div z c.2
      change z%c.2=c.1 at hit
      dsimp [f];rwa [hit] at e
    · rintro ⟨k,small,rfl⟩
      constructor
      · have h := Nat.mul_le_mul_left c.2 (show k+1 ≤ s by omega)
        rw [Nat.mul_succ] at h
        dsimp [f];omega
      · dsimp [f,inCell]
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
  rw [eq,card_image_of_injective,card_range,q,Nat.mul_div_cancel_left _ pos]
  intro a b eq
  exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel eq)

private theorem count (M : ℕ) (cs : List (ℕ × ℕ))
    (good : ∀ c ∈ cs, soundCell M c) (sep : cs.Pairwise apart) :
    (addresses M cs).card=mass M cs := by
  induction cs with
  | nil => simp [addresses,Hits,mass]
  | cons a l ih =>
    have parts := List.pairwise_cons.mp sep
    have union : addresses M (a::l) = single M a ∪ addresses M l := by
      ext z
      simp only [addresses,single,mem_union,mem_filter,mem_range,Hits,List.mem_cons]
      constructor
      · rintro ⟨h,c,hc,cell⟩
        rcases hc with rfl|hcl
        · exact Or.inl ⟨h,cell⟩
        · exact Or.inr ⟨h,c,hcl,cell⟩
      · rintro (⟨h,hit⟩|⟨h,c,mem,hit⟩)
        · exact ⟨h,a,Or.inl rfl,hit⟩
        · exact ⟨h,c,Or.inr mem,hit⟩
    have disj : Disjoint (single M a) (addresses M l) := by
      apply disjoint_left.mpr
      intro z za zl
      have ha := (mem_filter.mp za).2
      obtain ⟨c,hc,hz⟩ := (mem_filter.mp zl).2
      obtain ⟨div,unequal⟩ := parts.1 c hc
      apply unequal
      change z%a.2=a.1 at ha
      change z%c.2=c.1 at hz
      rw [← ha,← hz,Nat.mod_mod_of_dvd _ div]
    rw [union,card_union_of_disjoint disj,single_card (good _ (by simp)),
      ih (fun c hc => good c (List.mem_cons_of_mem _ hc)) parts.2]
    rfl

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
theorem paid_mass : (addresses 4782969 paidCells).card=59087 := by
  have g : paidCells.all (fun c => decide (soundCell 4782969 c))=true := by decide +kernel
  rw [count _ _ (fun c hc => of_decide_eq_true (List.all_eq_true.mp g c hc)) (by decide +kernel)]
  decide +kernel
theorem possible_mass : (addresses 4782969 possibleCells).card=1232244 := by
  have g : possibleCells.all (fun c => decide (soundCell 4782969 c))=true := by decide +kernel
  rw [count _ _ (fun c hc => of_decide_eq_true (List.all_eq_true.mp g c hc)) (by decide +kernel)]
  decide +kernel
#print axioms paid_mass
#print axioms possible_mass
end CollatzConjecture.CofactorFullChart

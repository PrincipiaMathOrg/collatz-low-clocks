import Collatz.Community.Ledger.RegistryPooledLookup
import Collatz.Community.Ledger.RegistryUntiedSignatureKernel

/-! Equal starting heights share one table lookup across all their clocks.
This grouping preserves the full signature multiset and each multiplicity. -/
namespace CollatzConjecture.RegistryPooledTopGroups

open RegistryPooledLookup RegistryPooledBoxBridge RegistryPooledPhysicalInput
open RegistryTransferNumerics RegistryEndpointCounts RegistryWeightTable
open private sort_perm from Collatz.Community.Ledger.RegistryUntiedSignatureKernel

structure HeightGroup where
  a : ℕ
  o : ℕ
  rates : List (ℕ × ℕ)

def allGroups : List HeightGroup := [
  ⟨8,8,[(16,1)]⟩,
  ⟨9,6,[(17,2),(18,3),(19,7),(21,2)]⟩,
  ⟨9,7,[(15,1),(17,3),(18,5),(19,14),(20,4),(21,3)]⟩,
  ⟨9,8,[(18,2),(19,8),(20,4),(21,1)]⟩,
  ⟨9,9,[(19,1),(21,1)]⟩,
  ⟨10,7,[(17,3),(19,41),(20,4),(21,53),(22,2)]⟩,
  ⟨10,8,[(18,8),(19,6),(20,9),(21,6),(22,1)]⟩,
  ⟨10,9,[(19,2),(20,3),(22,1)]⟩,
  ⟨11,7,[(17,7),(18,6),(19,19),(20,13),(21,23),(22,50),(23,60),(24,75),(25,144),(26,160),(27,162),(28,174),(29,80),(30,96),(31,69),(32,58)]⟩,
  ⟨11,8,[(16,10),(17,35),(18,38),(19,152),(20,39),(21,110),(22,134),(23,215),(24,449),(25,1023),(26,751),(27,1156),(28,703),(29,501),(30,407),(31,381),(32,294)]⟩,
  ⟨11,9,[(17,30),(18,20),(19,49),(20,34),(21,45),(22,65),(23,81),(24,250),(25,929),(26,574),(27,1005),(28,571),(29,303),(30,331),(31,208),(32,208)]⟩,
  ⟨11,10,[(17,11),(18,5),(19,10),(20,19),(21,19),(22,23),(23,23),(24,64),(25,152),(26,140),(27,540),(28,193),(29,112),(30,226),(31,142),(32,105)]⟩,
  ⟨11,11,[(17,1),(20,6),(21,4),(23,12),(24,10),(25,25),(26,18),(27,43),(28,35),(29,44),(30,33),(31,21),(32,27)]⟩,
  ⟨12,8,[(19,3),(20,4),(21,3),(22,12),(23,22),(24,26),(25,35),(26,55),(27,71),(28,68),(29,107),(30,100),(31,88),(32,114),(33,97),(34,62),(35,54),(36,24)]⟩,
  ⟨12,9,[(19,7),(20,3),(21,8),(22,22),(23,13),(24,51),(25,42),(26,85),(27,70),(28,77),(29,90),(30,137),(31,119),(32,117),(33,112),(34,81),(35,80),(36,18)]⟩,
  ⟨12,10,[(20,3),(21,2),(22,6),(23,13),(24,17),(25,12),(26,37),(27,38),(28,39),(29,69),(30,84),(31,64),(32,66),(33,52),(34,49),(35,54),(36,16)]⟩,
  ⟨12,11,[(20,1),(22,3),(23,1),(24,11),(25,5),(26,5),(27,16),(28,12),(29,18),(30,24),(31,12),(32,24),(33,16),(34,22),(35,15),(36,8)]⟩,
  ⟨12,12,[(22,1),(24,3),(25,2),(27,3),(28,2),(29,2),(30,5),(31,2),(32,4),(33,2),(34,1),(35,1),(36,3)]⟩,
  ⟨13,9,[(21,4),(24,6),(25,9),(26,23),(27,22),(28,11),(29,23),(30,22),(31,65),(32,35),(33,63),(34,35),(35,43),(36,46),(37,27),(38,15),(39,17),(40,1)]⟩,
  ⟨13,10,[(22,1),(24,9),(25,6),(26,13),(27,14),(28,36),(29,15),(30,49),(31,34),(32,61),(33,27),(34,34),(35,19),(36,25),(37,22),(38,16),(39,19),(40,5)]⟩,
  ⟨13,11,[(21,1),(25,4),(27,6),(28,14),(30,8),(31,21),(32,5),(33,10),(34,6),(35,9),(36,10),(37,5),(38,6),(39,2)]⟩,
  ⟨13,12,[(27,1),(31,2),(32,3),(33,1),(34,4),(37,2)]⟩,
  ⟨14,9,[(23,1),(26,3),(28,2),(29,1),(30,1),(31,1),(34,4),(35,4),(36,5),(37,4),(38,3),(39,6),(41,1)]⟩,
  ⟨14,10,[(26,3),(28,4),(29,4),(30,7),(31,3),(32,2),(33,5),(34,10),(35,8),(36,18),(37,15),(38,12),(39,7),(40,10),(41,9),(42,3),(43,3),(44,1)]⟩,
  ⟨14,11,[(24,1),(28,6),(30,7),(31,3),(32,11),(33,4),(34,4),(35,3),(36,4),(37,6),(38,2),(39,2),(40,1),(41,2),(42,3)]⟩,
  ⟨14,12,[(32,1),(33,1),(34,4),(35,2),(36,2),(37,3),(44,1)]⟩,
  ⟨14,13,[(37,1)]⟩,
  ⟨15,10,[(32,1),(33,1),(34,4),(38,1),(40,1),(42,2)]⟩,
  ⟨15,11,[(30,1),(33,1),(34,7),(36,2),(37,2),(38,1),(40,1)]⟩,
  ⟨15,12,[(32,1),(37,2),(39,1)]⟩,
  ⟨16,11,[(29,2),(30,6),(31,4),(35,1),(36,6),(38,4),(39,2),(40,4),(41,5),(42,2),(43,2),(44,3),(45,1),(47,1)]⟩,
  ⟨16,12,[(33,1),(34,1),(35,2),(37,3),(39,3),(41,1),(45,2)]⟩,
  ⟨16,13,[(36,4)]⟩,
  ⟨16,14,[(35,1),(38,1),(39,1),(45,1),(46,1),(47,1)]⟩,
  ⟨17,11,[(33,1),(40,1),(44,1),(48,1)]⟩,
  ⟨17,12,[(37,2),(42,1)]⟩]

def untiedGroups : List HeightGroup := [
  ⟨9,6,[(19,1),(21,1)]⟩,
  ⟨9,7,[(15,1),(19,1),(21,1)]⟩,
  ⟨9,8,[(19,1),(20,1)]⟩,
  ⟨10,7,[(20,1),(21,41)]⟩,
  ⟨10,8,[(18,8)]⟩,
  ⟨11,7,[(18,6),(19,19),(20,13),(21,10),(22,8),(23,22),(24,38),(25,89),(26,74),(27,70),(28,84),(29,33),(30,50),(31,34),(32,25)]⟩,
  ⟨11,8,[(16,10),(17,1),(18,35),(19,148),(20,33),(21,38),(22,19),(23,61),(24,253),(25,373),(26,313),(27,416),(28,344),(29,265),(30,250),(31,244),(32,161)]⟩,
  ⟨11,9,[(17,3),(18,20),(19,49),(20,26),(21,24),(22,12),(23,25),(24,144),(25,216),(26,189),(27,283),(28,284),(29,162),(30,216),(31,122),(32,104)]⟩,
  ⟨11,10,[(17,3),(18,5),(19,10),(20,9),(21,9),(23,3),(24,37),(25,88),(26,74),(27,176),(28,71),(29,60),(30,164),(31,97),(32,61)]⟩,
  ⟨11,11,[(17,1),(20,6),(21,1),(24,4),(25,17),(26,7),(27,34),(28,17),(29,28),(30,22),(31,14),(32,17)]⟩,
  ⟨12,8,[(19,3),(20,3),(21,2),(22,9),(23,5),(24,9),(25,10),(26,32),(27,40),(28,35),(29,34),(30,41),(31,37),(32,47),(33,37),(34,25),(35,29),(36,12)]⟩,
  ⟨12,9,[(19,7),(20,3),(21,6),(22,18),(23,5),(24,19),(25,24),(26,44),(27,33),(28,43),(29,42),(30,55),(31,49),(32,57),(33,35),(34,28),(35,31),(36,8)]⟩,
  ⟨12,10,[(20,2),(21,2),(22,6),(23,3),(24,5),(25,4),(26,10),(27,16),(28,21),(29,33),(30,39),(31,35),(32,33),(33,23),(34,21),(35,23),(36,9)]⟩,
  ⟨12,11,[(22,3),(23,1),(24,1),(25,3),(26,4),(27,7),(28,7),(29,12),(30,10),(31,5),(32,13),(33,9),(34,13),(35,4),(36,7)]⟩,
  ⟨12,12,[(22,1),(25,1),(27,1),(28,2),(29,2),(30,2),(31,1),(32,1),(33,2),(34,1),(36,3)]⟩,
  ⟨13,9,[(21,4),(24,6),(25,3),(26,9),(27,7),(28,2),(29,9),(30,6),(31,15),(32,15),(33,20),(34,9),(35,8),(36,7),(37,7),(38,4),(39,6)]⟩,
  ⟨13,10,[(22,1),(24,9),(25,2),(26,12),(27,6),(28,25),(29,4),(30,18),(31,14),(32,24),(33,9),(34,12),(35,7),(36,8),(37,5),(38,8),(39,4)]⟩,
  ⟨13,11,[(21,1),(27,5),(28,13),(30,3),(31,15),(32,3),(33,4),(34,2),(35,8),(36,3),(37,1),(39,2)]⟩,
  ⟨13,12,[(32,3),(34,4)]⟩,
  ⟨14,9,[(23,1),(26,2),(34,3),(39,3),(41,1)]⟩,
  ⟨14,10,[(26,3),(28,2),(29,3),(30,2),(31,1),(32,1),(34,4),(35,2),(36,4),(37,2),(38,3),(39,1),(40,2),(41,1),(42,2),(44,1)]⟩,
  ⟨14,11,[(24,1),(28,1),(30,6),(31,1),(32,7),(33,1),(34,1),(35,2),(36,2),(39,2),(42,1)]⟩,
  ⟨14,12,[(32,1),(34,3),(36,1),(37,1)]⟩,
  ⟨15,10,[(34,1),(42,1)]⟩,
  ⟨16,11,[(29,2),(30,6),(41,1),(44,1)]⟩,
  ⟨16,12,[(39,1),(45,2)]⟩,
  ⟨16,14,[(35,1),(47,1)]⟩,
  ⟨17,11,[(33,1)]⟩]

def sameHeight (u : Bool) := if u then untiedGroups else allGroups

abbrev Weight := ℕ × ℕ × ℕ × ℕ

def raw (u : Bool) : List Weight :=
  ((groups u).filter fun p => decide (0 < p.2)).map fun (e,n) => (e.a,e.o,e.b,n)

def grouped (u : Bool) : List Weight :=
  (sameHeight u).flatMap fun g => g.rates.map fun (b,n) => (g.a,g.o,b,n)

private def pack (v : Weight) : ℕ :=
  let (a,o,b,n) := v
  ((a*64+o)*64+b)*32768+n

private def decode (z : ℕ) : Weight :=
  (z/(32768*64*64),z/(32768*64)%64,z/32768%64,z%32768)

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

theorem regroup (u : Bool) : (raw u).Perm (grouped u) := by
  let sort := RegistryUntiedSignatureKernel.sort
  have l : ((raw u).map pack).map decode=raw u := by cases u <;> decide +kernel
  have r : ((grouped u).map pack).map decode=grouped u := by cases u <;> decide +kernel
  have same : sort ((raw u).map pack)=sort ((grouped u).map pack) := by cases u <;> decide +kernel
  have middle : (sort ((raw u).map pack)).Perm ((grouped u).map pack) := by
    rw [same]
    exact sort_perm _
  have h := (sort_perm ((raw u).map pack)).symm.trans middle
  simpa only [l,r] using h.map decode

private def cost (B : ℕ) (M : ℚ) (H : Option ℚ) (w : Weight) : ℕ :=
  let (a,o,b,n) := w
  n*price B M H ⟨a,b,o,0,0⟩

theorem mass_grouped (u : Bool) (B : ℕ) (M : ℚ) (H : Option ℚ) :
    mass u B M H=((grouped u).map (cost B M H)).sum := by
  rw [←((regroup u).map (cost B M H)).sum_eq]
  unfold mass raw
  generalize groups u=rows
  induction rows with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨e,n⟩ := p
    cases e
    by_cases z : n=0
    · simp [z,ih]
    · have pos : 0 < n := by omega
      simp only [List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true_eq,pos,if_true,cost]
      rw [ih] <;> rfl

def sourceRatio (g : HeightGroup) : Ratio := ⟨100*3^g.o,99*2^g.a⟩

private theorem source_valid (g : HeightGroup) : (sourceRatio g).Valid := by
  unfold sourceRatio Ratio.Valid
  positivity

private theorem source_val (g : HeightGroup) : (sourceRatio g).val=sourceStart g.a g.o := by
  unfold sourceRatio Ratio.val sourceStart height
  push_cast
  rw [div_mul_div_comm]

def probe (U : Bank UpperSample) (s : Ratio) : Option (List ℕ) :=
  match U.search true (fun e => decide (s.LE e.ratio)) with
  | none => none
  | some e => if s.LE e.ratio then some e.counts else none

def depths (g : HeightGroup) (B : ℕ) (count : Option (List ℕ)) : ℕ :=
  match count with
  | none => (g.rates.map fun (b,n) => n*2^(B-b)).sum
  | some d => (g.rates.map fun (b,n) => n*(d[B-b]?.getD (2^(B-b)))).sum

def fastTop (U : Bank UpperSample) (u : Bool) (B : ℕ) (M : Ratio) (H : Option Ratio) : ℕ :=
  ((sameHeight u).map fun gr =>
    let s := sourceRatio gr
    if M.LE s then depths gr B (H.bind (fun h => probe U (s.mul h))) else 0).sum

open private count_mono count_unlimited upper_at from Collatz.Community.Ledger.RegistryPooledLookup

private theorem probe_sound {U : Bank UpperSample} {D : ℕ} (cert : U.check (upperOK D)=true)
    {s : Ratio} (hs : s.Valid) (R : ℕ) :
    count (weakGate s.val) R (fun _=>true) ≤
      (match probe U s with | none => 2^R | some d => d[R]?.getD (2^R)) := by
  cases found : U.search true (fun e => decide (s.LE e.ratio)) with
  | none =>
    simpa only [probe,found] using count_unlimited s.val R
  | some e =>
    by_cases bound : s.LE e.ratio
    · simp only [probe,found,if_pos bound]
      cases tag : e.counts[R]? with
      | none => simpa [tag] using count_unlimited s.val R
      | some n =>
        have sample : upperOK D e=true := Bank.search_checked cert found
        simp only [tag,Option.getD_some]
        rw [upper_at sample tag]
        have pos : e.ratio.Valid := of_decide_eq_true (Bool.and_eq_true_iff.mp sample).1
        exact count_mono ((Ratio.le_iff hs pos).mp bound) R
    · simpa only [probe,found,if_neg bound] using count_unlimited s.val R


private theorem mass_group {g : HeightGroup} {U : Bank UpperSample} {D : ℕ}
    (cert : U.check (upperOK D)=true) (B : ℕ) {M : Ratio} {H : Option Ratio}
    (hm : M.Valid) (hh : ∀ r ∈ H.toList, r.Valid) :
    ((g.rates.map fun (b,n) => cost B M.val (H.map Ratio.val) (g.a,g.o,b,n))).sum ≤
      (if M.LE (sourceRatio g) then depths g B (H.bind (fun h => probe U ((sourceRatio g).mul h))) else 0) := by
  have m : M.LE (sourceRatio g) ↔ M.val ≤ sourceStart g.a g.o := by
    simpa only [source_val] using Ratio.le_iff hm (source_valid g)
  by_cases possible : M.LE (sourceRatio g)
  · rw [if_pos possible]
    have mp := m.mp possible
    cases H with
    | none => simp [cost,price,mp,depths]
    | some h =>
      have each (b : ℕ) := probe_sound cert (Ratio.mul_valid (source_valid g) (hh h (by simp))) (B-b)
      dsimp only [Option.bind_some]
      cases found : probe U ((sourceRatio g).mul h) with
      | none =>
        unfold depths
        apply RegistryHistogramFold.sum_le
        intro p _
        obtain ⟨b,n⟩ := p
        simpa only [cost,price,if_pos mp,found,Ratio.mul_val,source_val,Option.map_some] using Nat.mul_le_mul_left n (each b)
      | some d =>
        unfold depths
        apply RegistryHistogramFold.sum_le
        intro p _
        obtain ⟨b,n⟩ := p
        simpa only [cost,price,if_pos mp,found,Ratio.mul_val,source_val,Option.map_some] using Nat.mul_le_mul_left n (each b)
  · rw [if_neg possible]
    have neg : ¬ M.val ≤ sourceStart g.a g.o := fun h => possible (m.mpr h)
    simp [cost,price,neg]

theorem fastTop_sound {U : Bank UpperSample} {D : ℕ} (cert : U.check (upperOK D)=true)
    (u : Bool) (B : ℕ) {M : Ratio} {H : Option Ratio}
    (hm : M.Valid) (hh : ∀ r ∈ H.toList, r.Valid) :
    mass u B M.val (H.map Ratio.val) ≤ fastTop U u B M H := by
  rw [mass_grouped]
  unfold grouped fastTop
  generalize sameHeight u=gs
  induction gs with
  | nil => exact le_rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons,List.map_append,List.map_map,List.sum_append,List.map_cons,List.sum_cons,Function.comp_def]
    exact Nat.add_le_add (mass_group cert B hm hh) ih

#print axioms fastTop_sound
end CollatzConjecture.RegistryPooledTopGroups

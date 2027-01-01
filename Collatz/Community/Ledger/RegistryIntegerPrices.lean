import Collatz.Community.Ledger.RegistryTransferNumerics

/-! Cross-multiplied height tests let the kernel check a three-bin
certificate using integer additions, products and comparisons throughout. -/
namespace CollatzConjecture.RegistryIntegerPrices
open RegistryTransferNumerics RegistryEndpointCounts

def headNumerator (a d j : ℕ) := 99*3^(5+j)*2^a
def headDenominator (d o : ℕ) := 100*2^(6+d)*3^o

def gtGate (N D : ℕ) := fun i v => decide (D*2^i < N*3^v)
def geGate (N D : ℕ) := fun i v => decide (D*2^i ≤ N*3^v)
def natEnd (N D R : ℕ) := fun v => decide (32*(D*2^R) ≤ N*3^v)
def heads (d j : ℕ) := count (gtGate (3^5) (2^6)) d (fun v => decide (v=j))

def outs (a b o R lo : ℕ) :=
  let d:=b-8
  let D:=headDenominator d o
  ((List.range (d+1)).map (fun j =>
    let N:=headNumerator a d j
    if D<N then heads d j * count (gtGate (lo*N) D) R (natEnd (lo*N) D R) else 0)).sum

def ins (R i : ℕ) :=
  if i<2 then count (geGate (low (i+1)) 1) R (fun _ => true) else 2^R

def check (a b o R micro : ℕ) :=
  (List.range 3).all fun i => decide (1000000*ins R i ≤ micro*outs a b o R (low i))

private theorem decides {p q : Prop} [Decidable p] [Decidable q] (same : p ↔ q) :
    decide p=decide q := by
  by_cases yes : p
  · simp [yes,same.mp yes]
  · have no : ¬q := fun h => yes (same.mpr h)
    simp [yes,no]

private theorem numerator_denominator (N D i v : ℕ) :
    ((N:ℚ)/D)*height i v=((N*3^v:ℕ):ℚ)/(D*2^i:ℕ) := by
  push_cast
  unfold height
  rw [div_mul_div_comm]

private theorem strict (N D : ℕ) (pos : 0<D) : strictGate ((N:ℚ)/D)=gtGate N D := by
  funext i v
  unfold strictGate gtGate
  apply decides
  rw [numerator_denominator]
  have h : (0:ℚ)< (D*2^i:ℕ) := by positivity
  rw [lt_div_iff₀ h,one_mul]
  norm_cast

private theorem weak (N D : ℕ) (pos : 0<D) : weakGate ((N:ℚ)/D)=geGate N D := by
  funext i v
  unfold weakGate geGate
  apply decides
  rw [numerator_denominator]
  have h : (0:ℚ)< (D*2^i:ℕ) := by positivity
  rw [le_div_iff₀ h,one_mul]
  norm_cast

private theorem ending (N D R : ℕ) (pos : 0<D) : endGate ((N:ℚ)/D) R=natEnd N D R := by
  funext v
  unfold endGate natEnd
  apply decides
  rw [numerator_denominator]
  have h : (0:ℚ)< (D*2^R:ℕ) := by positivity
  rw [le_div_iff₀ h]
  norm_cast

private theorem head_compatible (d j : ℕ) : headCount d j=heads d j := by
  unfold headCount heads headPart headStart height
  rw [show (3:ℚ)^5/2^6=((3^5:ℕ):ℚ)/(2^6:ℕ) by norm_num,strict _ _ (by decide)]

private theorem scale_formula (a d o j lo : ℕ) :
    (lo:ℚ)*(height (6+d) (5+j)/sourceStart a o)=
      ((lo*headNumerator a d j:ℕ):ℚ)/(headDenominator d o:ℕ) := by
  unfold sourceStart height headNumerator headDenominator
  push_cast
  field_simp
  <;> ring

private theorem compare_head (a d o j : ℕ) :
    sourceStart a o<height (6+d) (5+j) ↔ headDenominator d o<headNumerator a d j := by
  have one := scale_formula a d o j 1
  simp only [Nat.cast_one,one_mul,Nat.one_mul] at one
  have pos : 0<sourceStart a o := by unfold sourceStart height;positivity
  have den : 0<(headDenominator d o:ℚ) := by unfold headDenominator;positivity
  have eqv : 1<height (6+d) (5+j)/sourceStart a o ↔ sourceStart a o<height (6+d) (5+j) := by
    rw [lt_div_iff₀ pos,one_mul]
  rw [←eqv,one,lt_div_iff₀ den,one_mul]
  norm_cast

theorem out_eq (a b o R lo : ℕ) : outputCount a b o R lo=outs a b o R lo := by
  unfold outputCount outs
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  dsimp only
  by_cases hit : headDenominator (b-8) o<headNumerator a (b-8) j
  · rw [if_pos hit,if_pos ((compare_head ..).mpr hit),scale_formula,head_compatible,
      strict _ _ (by unfold headDenominator;positivity),ending _ _ _ (by unfold headDenominator;positivity)]
  · rw [if_neg hit,if_neg (fun x => hit ((compare_head ..).mp x))]

theorem in_eq (R i : ℕ) : inputCount R i=ins R i := by
  unfold inputCount ins
  split
  · have eq : weakGate (low (i+1):ℚ)=geGate (low (i+1)) 1 := by
      simpa only [Nat.cast_one,div_one] using weak (low (i+1)) 1 (by decide)
    rw [eq]
  · rfl

theorem equivalent (a b o R micro : ℕ) : checkPrice a b o R micro=check a b o R micro := by
  unfold checkPrice check
  simp only [out_eq,in_eq]

end CollatzConjecture.RegistryIntegerPrices


/-! A head ballot row is computed once for each length, instead of
rerunning the full recurrence for each terminal head weight. -/
namespace CollatzConjecture.RegistryHeadCache
open RegistryBallotWords RegistryEndpointCounts RegistryTransferNumerics RegistryIntegerPrices
open FullHorizonOccupancy
open private row_as_map from Collatz.Community.Ledger.TriplingFullHorizonBallotCensus

private theorem row_lookup (g : Gate) (d j : ℕ) :
    ((ballotRow g d)[j]?).getD 0=ballotCount g d j := by
  rw [row_as_map,List.getElem?_map]
  by_cases h : j<d+1
  · simp [List.getElem?_range h]
  · have absent : (List.range (d+1))[j]?=none := List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)
    have zero : ballotCount g d j=0 := by
      rw [←cell_card]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hw
      have len := (mem_family.mp mem).1
      have weight : w.count true ≤ w.length := List.count_le_length ..
      omega
    simp [absent,zero]

theorem exact_head (d j : ℕ) :
    heads d j=((ballotRow (gtGate (3^5) (2^6)) d)[j]?).getD 0 := by
  classical
  let g:=gtGate (3^5) (2^6)
  have eq : selected g d (fun v => decide (v=j))=(family g d).filter (fun w => w.count true=j) := by
    ext w
    simp [selected]
  rw [row_lookup,←cell_card,←eq]
  exact (card_selected ..).symm

def fastOuts (a b o R lo : ℕ) :=
  let d:=b-8
  let D:=headDenominator d o
  let hs:=ballotRow (gtGate (3^5) (2^6)) d
  ((List.range (d+1)).map (fun j =>
    let N:=headNumerator a d j
    if D<N then (hs[j]?).getD 0 * count (gtGate (lo*N) D) R (natEnd (lo*N) D R) else 0)).sum

theorem output_cached (a b o R lo : ℕ) : outputCount a b o R lo=fastOuts a b o R lo := by
  rw [out_eq]
  simp only [outs,fastOuts,exact_head]

def check (a b o R micro : ℕ) :=
  (List.range 3).all fun i => decide (1000000*ins R i ≤ micro*fastOuts a b o R (low i))

theorem equivalent (a b o R micro : ℕ) :
    checkPrice a b o R micro=check a b o R micro := by
  simp only [checkPrice,check,output_cached,in_eq]

end CollatzConjecture.RegistryHeadCache

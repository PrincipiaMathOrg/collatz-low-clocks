import Collatz.Community.Ledger.S3SplitPrecision

/-! A short boundary budget. Under failure of the desired full rise
bound, the second rise exceeds q. Boundary falls can therefore be checked
with the smaller exponent q, using only the original pattern precision.
No oversized high-precision inverse is needed. Alick/Marshall, C4, original
Run/cofactor and weighted-budget credits are retained. Zero rows alone. -/
namespace CollatzConjecture.RiseShort
open Collatz.TwoRise RiseSparse.Kernel RiseSparse.Blocks RiseSplit
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

def boundaryCheck (N E q a c : ℕ) : Bool :=
  Nat.blt 0 q && Nat.ble q E &&
    (let A:=Nat.sub N a
     let W:=Nat.add A E
     let y:=Nat.shiftRight c A
     let z:=lowScan y E 0
     Nat.beq (Nat.land (Nat.shiftRight y z) 1) 1 &&
       dRange q A W c (lo c q) (Nat.add z 1) A)

theorem pair_of_short {N B a E q c z : ℕ}
    (ha : a<N) (hbudget : N+E≤B) (hq : 0<q) (hqE : q≤E)
    (hc : 3^a*c%2^((N-a)+E)=1) (hcW : c<2^((N-a)+E))
    (hp : patOK2 (B+1-a) (N-a) ((N-a)+E) c (c%2^(B+1-a)) E 1=true)
    (hbit : c.testBit ((N-a)+z)=true)
    (hhi : dRange q (N-a) ((N-a)+E) c (c%2^q) (z+1) (N-a)=true) :
    PairCond N B a := by
  intro t e b u ht hs he hr
  apply Nat.le_of_not_lt
  intro hbad
  have htA:=source_cofactor_lt ha ht hs
  by_cases heA : e<N-a
  · exact low_fall_excludes ha hbudget hc hp ht hs he heA hr (by omega)
  · by_cases hz : (N-a)+z<e
    · exact bit_false hc hr hcW hbit (Nat.le_add_right _ _) hz htA
    · have hd:=dRange_sound _ _ hhi (e-(N-a)) (by omega)
      rw [Nat.add_sub_cancel' (by omega : N-a≤e)] at hd
      exact directOK_false (B:=a+q-1) (dOK_sound hd) hc hr
        (by congr 1;omega) rfl rfl rfl (by omega) htA

theorem checks_sound {N B a E q c : ℕ}
    (hL : lowCheck N B E a c=true)
    (hB : boundaryCheck N E q a c=true) : PairCond N B a := by
  simp only [lowCheck,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,
    Nat.add_eq,Nat.sub_eq,lo_eq] at hL
  obtain ⟨⟨⟨ha,hbudget⟩,hi⟩,hp⟩:=hL
  obtain ⟨hc,hcW⟩:=inverseCheck_sound hi
  simp only [boundaryCheck,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,
    Nat.add_eq,Nat.sub_eq,lo_eq] at hB
  obtain ⟨⟨hq,hqE⟩,hbit,hhi⟩:=hB
  let A:=N-a
  let z:=lowScan (Nat.shiftRight c A) E 0
  have hb : c.testBit (A+z)=true := by
    have hz : (c >>> A).testBit z=true := by
      rw [Nat.testBit_eq_decide_div_mod_eq,←Nat.shiftRight_eq_div_pow]
      have h:=hbit
      rw [Nat.beq_eq,Nat.land_eq,shiftRight_eq',Nat.and_one_is_mod] at h
      have hm : ((c >>> A) >>> z)%2=1 := by
        simpa only [A,z,shiftRight_eq'] using h
      simp only [hm,decide_true]
    simpa only [Nat.testBit_shiftRight,Nat.add_comm] using hz
  exact pair_of_short ha hbudget hq hqE hc hcW hp hb hhi

def check (N B E q a c : ℕ) : Bool :=
  lowCheck N B E a c && boundaryCheck N E q a c

theorem check_sound {N B E q a c : ℕ} (h : check N B E q a c=true) :
    PairCond N B a := by
  rw [check,Bool.and_eq_true] at h
  exact checks_sound h.1 h.2

theorem checked_range {N B top h σ E q c : ℕ}
    (hc : check (N+σ) (B-h) E q top c=true)
    (hσ : 3*h≤5*σ) (hhB : h≤B) : RangeCond N B top (top+h+1) := by
  intro a ha hb haN
  exact block_sound hσ hhB ha (by omega) (check_sound hc)

end CollatzConjecture.RiseShort
#print axioms CollatzConjecture.RiseShort.pair_of_short
#print axioms CollatzConjecture.RiseShort.check_sound
#print axioms CollatzConjecture.RiseShort.checked_range

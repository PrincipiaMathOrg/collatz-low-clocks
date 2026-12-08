import Collatz.Community.Ledger.PadePrimeFreeCore

set_option Elab.async true

/-! Component: PrimeFreeLeafBatch4 (own proof; upstream credit retained above). -/
namespace CollatzConjecture.PrimeFreeLeafData.Batch4
open PadeInterval PadeCornerEvaluation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def e0 : WitnessRef := ⟨59,[5,5,7,5,7,5,6],true,1⟩
theorem c0 : checkRef e0 = true := by decide +kernel
def e1 : WitnessRef := ⟨59,[5,5,7,5,6,5],true,1⟩
theorem c1 : checkRef e1 = true := by decide +kernel
def e2 : WitnessRef := ⟨59,[5,5,6,5,7,5],true,1⟩
theorem c2 : checkRef e2 = true := by decide +kernel
def e3 : WitnessRef := ⟨59,[5,5,6,5,6],true,1⟩
theorem c3 : checkRef e3 = true := by decide +kernel
def e4 : WitnessRef := ⟨60,[5,5,7,5,7,5,7,5],true,2⟩
theorem c4 : checkRef e4 = true := by decide +kernel
def e5 : WitnessRef := ⟨60,[5,5,7,5,7,5,7,4,7,0,5,2],true,1⟩
theorem c5 : checkRef e5 = true := by decide +kernel
def e6 : WitnessRef := ⟨60,[5,5,7,5,7,5,6,5],true,2⟩
theorem c6 : checkRef e6 = true := by decide +kernel
def e7 : WitnessRef := ⟨60,[5,5,7,5,6,5,7,5],true,2⟩
theorem c7 : checkRef e7 = true := by decide +kernel
def e8 : WitnessRef := ⟨60,[5,5,7,5,6,5,6,5],true,2⟩
theorem c8 : checkRef e8 = true := by decide +kernel
def e9 : WitnessRef := ⟨60,[5,5,6,5,7,5],true,2⟩
theorem c9 : checkRef e9 = true := by decide +kernel
def e10 : WitnessRef := ⟨60,[5,5,6,5,6,5],true,2⟩
theorem c10 : checkRef e10 = true := by decide +kernel
def e11 : WitnessRef := ⟨61,[5,5,7,5,7,5,7,5],true,2⟩
theorem c11 : checkRef e11 = true := by decide +kernel
def e12 : WitnessRef := ⟨61,[5,5,7,5,7,5,6,5],true,2⟩
theorem c12 : checkRef e12 = true := by decide +kernel
def e13 : WitnessRef := ⟨61,[5,5,7,5,6,5,7,5],true,2⟩
theorem c13 : checkRef e13 = true := by decide +kernel
def e14 : WitnessRef := ⟨61,[5,5,7,5,6,5,6],true,2⟩
theorem c14 : checkRef e14 = true := by decide +kernel
def e15 : WitnessRef := ⟨61,[5,5,6,5,7,5],true,2⟩
theorem c15 : checkRef e15 = true := by decide +kernel
def e16 : WitnessRef := ⟨61,[5,5,6,5,6,5],true,2⟩
theorem c16 : checkRef e16 = true := by decide +kernel
def e17 : WitnessRef := ⟨62,[5,5,7,5,7,5,7,5,7,0,5],false,0⟩
theorem c17 : checkRef e17 = true := by decide +kernel
def e18 : WitnessRef := ⟨62,[5,5,7,5,7,5,7,5,6,0,5],false,0⟩
theorem c18 : checkRef e18 = true := by decide +kernel
def e19 : WitnessRef := ⟨62,[5,5,7,5,7,5,6,5,7,0,5],false,0⟩
theorem c19 : checkRef e19 = true := by decide +kernel
def e20 : WitnessRef := ⟨62,[5,5,7,5,7,5,6,5,6,0],false,0⟩
theorem c20 : checkRef e20 = true := by decide +kernel
def e21 : WitnessRef := ⟨62,[5,5,7,5,6,5,7,5,7,0],false,0⟩
theorem c21 : checkRef e21 = true := by decide +kernel
def e22 : WitnessRef := ⟨62,[5,5,7,5,6,5,7,5,6,0],false,0⟩
theorem c22 : checkRef e22 = true := by decide +kernel
def e23 : WitnessRef := ⟨62,[5,5,7,5,6,5,6,5,7,0],false,0⟩
theorem c23 : checkRef e23 = true := by decide +kernel
def e24 : WitnessRef := ⟨62,[5,5,7,5,6,5,6,5,6,0],false,0⟩
theorem c24 : checkRef e24 = true := by decide +kernel
def e25 : WitnessRef := ⟨62,[5,5,6,5,7,5,7,5,7,0],false,0⟩
theorem c25 : checkRef e25 = true := by decide +kernel
def e26 : WitnessRef := ⟨62,[5,5,6,5,7,5,7,5,6,0],false,0⟩
theorem c26 : checkRef e26 = true := by decide +kernel
def e27 : WitnessRef := ⟨62,[5,5,6,5,7,5,6,5,7,0],false,0⟩
theorem c27 : checkRef e27 = true := by decide +kernel
def e28 : WitnessRef := ⟨62,[5,5,6,5,7,5,6,5,6,0],false,0⟩
theorem c28 : checkRef e28 = true := by decide +kernel
def e29 : WitnessRef := ⟨62,[5,5,6,5,6,5,7,5,7,0],false,0⟩
theorem c29 : checkRef e29 = true := by decide +kernel
def e30 : WitnessRef := ⟨62,[5,5,6,5,6,5,7,5,6,0],false,0⟩
theorem c30 : checkRef e30 = true := by decide +kernel
def e31 : WitnessRef := ⟨62,[5,5,6,5,6,5,6,5,7,0],false,0⟩
theorem c31 : checkRef e31 = true := by decide +kernel
def entries : List WitnessRef := [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31]
theorem checked : entries.all checkRef = true := by
  simp only [entries,List.all_cons,List.all_nil,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,Bool.true_and]
#print axioms checked
end CollatzConjecture.PrimeFreeLeafData.Batch4


/-! Component: PrimeFreeLeafBatch5 (own proof; upstream credit retained above). -/
namespace CollatzConjecture.PrimeFreeLeafData.Batch5
open PadeInterval PadeCornerEvaluation
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def e0 : WitnessRef := ⟨62,[5,5,6,5,6,5,6,5,6,0],false,0⟩
theorem c0 : checkRef e0 = true := by decide +kernel
def e1 : WitnessRef := ⟨63,[5,5,7,5,7,5,7,5,7,0,5],false,0⟩
theorem c1 : checkRef e1 = true := by decide +kernel
def e2 : WitnessRef := ⟨63,[5,5,7,5,7,5,7,5,6,0,5],false,0⟩
theorem c2 : checkRef e2 = true := by decide +kernel
def e3 : WitnessRef := ⟨63,[5,5,7,5,7,5,6,5,7,0,5],false,0⟩
theorem c3 : checkRef e3 = true := by decide +kernel
def e4 : WitnessRef := ⟨63,[5,5,7,5,7,5,6,5,6,0],false,0⟩
theorem c4 : checkRef e4 = true := by decide +kernel
def e5 : WitnessRef := ⟨63,[5,5,7,5,6,5,7,5,7,0],false,0⟩
theorem c5 : checkRef e5 = true := by decide +kernel
def e6 : WitnessRef := ⟨63,[5,5,7,5,6,5,7,5,6,0],false,0⟩
theorem c6 : checkRef e6 = true := by decide +kernel
def e7 : WitnessRef := ⟨63,[5,5,7,5,6,5,6,5,7,0],false,0⟩
theorem c7 : checkRef e7 = true := by decide +kernel
def e8 : WitnessRef := ⟨63,[5,5,7,5,6,5,6,5,6,0],false,0⟩
theorem c8 : checkRef e8 = true := by decide +kernel
def e9 : WitnessRef := ⟨63,[5,5,6,5,7,5,7,5,7,0],false,0⟩
theorem c9 : checkRef e9 = true := by decide +kernel
def e10 : WitnessRef := ⟨63,[5,5,6,5,7,5,7,5,6,0],false,0⟩
theorem c10 : checkRef e10 = true := by decide +kernel
def e11 : WitnessRef := ⟨63,[5,5,6,5,7,5,6,5,7,0],false,0⟩
theorem c11 : checkRef e11 = true := by decide +kernel
def e12 : WitnessRef := ⟨63,[5,5,6,5,7,5,6,5,6,0],false,0⟩
theorem c12 : checkRef e12 = true := by decide +kernel
def e13 : WitnessRef := ⟨63,[5,5,6,5,6,5,7,5,7,0],false,0⟩
theorem c13 : checkRef e13 = true := by decide +kernel
def e14 : WitnessRef := ⟨63,[5,5,6,5,6,5,7,5,6,0],false,0⟩
theorem c14 : checkRef e14 = true := by decide +kernel
def e15 : WitnessRef := ⟨63,[5,5,6,5,6,5,6,5,7,0],false,0⟩
theorem c15 : checkRef e15 = true := by decide +kernel
def e16 : WitnessRef := ⟨63,[5,5,6,5,6,5,6,5,6,0],false,0⟩
theorem c16 : checkRef e16 = true := by decide +kernel
def e17 : WitnessRef := ⟨87,[5,5,7,5,7,5,7,5],true,1⟩
theorem c17 : checkRef e17 = true := by decide +kernel
def e18 : WitnessRef := ⟨87,[5,5,7,5,7,5,7,4,7,0,5],true,1⟩
theorem c18 : checkRef e18 = true := by decide +kernel
def e19 : WitnessRef := ⟨87,[5,5,7,5,7,5,7,4,7,0,4,2],true,3⟩
theorem c19 : checkRef e19 = true := by decide +kernel
def e20 : WitnessRef := ⟨87,[5,5,7,5,7,5,7,4,7,1,5],true,1⟩
theorem c20 : checkRef e20 = true := by decide +kernel
def e21 : WitnessRef := ⟨87,[5,5,7,5,7,5,7,4,6,0,5],true,1⟩
theorem c21 : checkRef e21 = true := by decide +kernel
def e22 : WitnessRef := ⟨87,[5,5,7,5,7,5,7,4,6,1,5],true,1⟩
theorem c22 : checkRef e22 = true := by decide +kernel
def e23 : WitnessRef := ⟨87,[5,5,7,5,7,5,6,5],true,1⟩
theorem c23 : checkRef e23 = true := by decide +kernel
def e24 : WitnessRef := ⟨87,[5,5,7,5,7,5,6,4,7,0,5],true,1⟩
theorem c24 : checkRef e24 = true := by decide +kernel
def e25 : WitnessRef := ⟨87,[5,5,7,5,7,5,6,4,7,1,5],true,1⟩
theorem c25 : checkRef e25 = true := by decide +kernel
def e26 : WitnessRef := ⟨87,[5,5,7,5,7,5,6,4,6,0,5],true,1⟩
theorem c26 : checkRef e26 = true := by decide +kernel
def e27 : WitnessRef := ⟨87,[5,5,7,5,7,5,6,4,6,1,5],true,1⟩
theorem c27 : checkRef e27 = true := by decide +kernel
def e28 : WitnessRef := ⟨87,[5,5,7,5,6,5,7,5],true,1⟩
theorem c28 : checkRef e28 = true := by decide +kernel
def e29 : WitnessRef := ⟨87,[5,5,7,5,6,5,7,4,7,0],true,1⟩
theorem c29 : checkRef e29 = true := by decide +kernel
def e30 : WitnessRef := ⟨87,[5,5,7,5,6,5,7,4,7,1,5],true,1⟩
theorem c30 : checkRef e30 = true := by decide +kernel
def e31 : WitnessRef := ⟨87,[5,5,7,5,6,5,7,4,6],true,1⟩
theorem c31 : checkRef e31 = true := by decide +kernel
def entries : List WitnessRef := [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31]
theorem checked : entries.all checkRef = true := by
  simp only [entries,List.all_cons,List.all_nil,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,Bool.true_and]
#print axioms checked
end CollatzConjecture.PrimeFreeLeafData.Batch5

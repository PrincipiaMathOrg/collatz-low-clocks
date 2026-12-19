import Collatz.Community.Ledger.WalletPortPumpCut
namespace CollatzConjecture.WalletNativePumpTable
open WalletPortPumpCut (verdict)
open WalletTernaryTables
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
theorem c29_0_status : c29_0.map verdict = [1,1,1,1,1,1,1,1,1,1,1,1,1,1] := by decide +kernel
theorem c29_1_status : c29_1.map verdict = [1,1,1,1,1,1,1,1,1,1,1,1,1,1] := by decide +kernel
theorem c29_2_status : c29_2.map verdict = [1,1,1,1,1,1,1,1,1,1,1,1,1,1] := by decide +kernel
theorem c29_3_status : c29_3.map verdict = [1,1,1,1,1,1,1,1,1,1,1,1,1,1] := by decide +kernel
theorem c29_4_status : c29_4.map verdict = [1,1,1,1,1,1,1,1,1,1,1,1,1,1] := by decide +kernel
theorem c29_5_status : c29_5.map verdict = [1,1,1,1,1,1,1,1,1,1,1,1,1,1] := by decide +kernel
theorem c29_6_status : c29_6.map verdict = [1,1,1,1,1,1,1,1,1,1,1,1,1,1] := by decide +kernel
theorem c29_7_status : c29_7.map verdict = [1,1,1,1,1,1,1,1,1] := by decide +kernel
theorem c40_0_status : c40_0.map verdict = [0,0,0,1,1,1,1,1,1,1,1,0,0,1] := by decide +kernel
theorem c40_1_status : c40_1.map verdict = [1,1,1,0,1,1,1,1,1,0,1,1,1,0] := by decide +kernel
theorem c40_2_status : c40_2.map verdict = [1,1,1,1,1,0,1,1,0,1,1,0,1,1] := by decide +kernel
theorem c40_3_status : c40_3.map verdict = [0,1,0,1,0,1,1,1,1,1,1,1,0,1] := by decide +kernel
theorem c40_4_status : c40_4.map verdict = [1,1,1,1,1,1,1,0,1,1,1,1,1,1] := by decide +kernel
theorem c40_5_status : c40_5.map verdict = [1,1,1,1,1,1,1,1,1,0,1,0,1,1] := by decide +kernel
theorem c40_6_status : c40_6.map verdict = [1,1,1,1,1,1,1,1,1,1,1,1,0,0] := by decide +kernel
theorem c40_7_status : c40_7.map verdict = [1,1,0,1,1,1,1,0,1,1,1,1,0,1] := by decide +kernel
theorem c40_8_status : c40_8.map verdict = [1,1,1,1,1,1,1,1,1,1,1,0,1,1] := by decide +kernel
theorem c40_9_status : c40_9.map verdict = [1,1,1,1,1,1] := by decide +kernel
def v29 : List ℕ := [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
theorem full29 : r29.map verdict = v29 := by simp only [r29,List.map_append,c29_0_status,c29_1_status,c29_2_status,c29_3_status,c29_4_status,c29_5_status,c29_6_status,c29_7_status]; rfl
def v40 : List ℕ := [0,0,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,0,1,1,1,1,1,0,1,1,1,0,1,1,1,1,1,0,1,1,0,1,1,0,1,1,0,1,0,1,0,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,1,1,0,1,1,1,1,0,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1]
theorem full40 : r40.map verdict = v40 := by simp only [r40,List.map_append,c40_0_status,c40_1_status,c40_2_status,c40_3_status,c40_4_status,c40_5_status,c40_6_status,c40_7_status,c40_8_status,c40_9_status]; rfl
theorem census : (v29.count 1,v29.count 2,v40.count 1,v40.count 2)=(107,0,108,0) := by decide +kernel
theorem no_legal {b e} (hit:e∈book b) : verdict e<2 := by
  have mem:verdict e∈(book b).map verdict:=List.mem_map_of_mem hit
  have all:((book b).map verdict).all (fun v=>decide (v<2))=true := by
    cases b with
    | false => change (r29.map verdict).all _=true; rw [full29];decide +kernel
    | true => change (r40.map verdict).all _=true; rw [full40];decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all _ mem)
theorem impossible {b e} (hit:e∈book b) {d} (le:d≤e.j-20)
    (geo:WalletPortPumpCut.geometric (WalletPortPumpCut.step^[d] (WalletPortPumpCut.start e)))
    {m R w:ℕ} (pos:0 < m): ¬WalletPortPumpCut.Inserted e (WalletPortPumpCut.step^[d] (WalletPortPumpCut.start e)) d m R w :=
  WalletPortPumpCut.blocked (no_legal hit) le geo pos
#print axioms census
#print axioms impossible
end CollatzConjecture.WalletNativePumpTable

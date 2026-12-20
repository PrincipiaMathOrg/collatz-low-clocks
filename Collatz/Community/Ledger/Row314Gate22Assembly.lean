import Collatz.Community.Ledger.Row314Gate22Chunks
import Collatz.Community.Ledger.GateK22Ready
import Collatz.Community.Ledger.GateK22SubReady

/-! Original B22 Shield purchase using the published helper and shard tables. -/
namespace CollatzConjecture.Row314Gate22Assembly
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314CertifiedBudgetRank (Supports)
open Row314PrepaidFrontier (old)
open Axis40FactoryWitness (edgesOk edgesOk_append)
open Row314Gate22Chunks
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

section
open GateK22Witness
open GateK22Helpers (X E J)

private def mainEdges : List Nat := Es0 ++ (Es1 ++ (Es2 ++ Es3))

private theorem main_length : mainEdges.length = 2^(11+4) := by
  simp only [mainEdges,List.length_append,Es0_length,Es1_length,Es2_length,Es3_length]
  decide +kernel

private theorem main_edges : edgesOk G CS 18899 X E J 0 mainEdges = true := by
  unfold mainEdges
  apply edgesOk_append _ _ 0 8192 (by rw [Es0_length]) Es0_ok
  apply edgesOk_append _ _ 8192 16384 (by rw [Es1_length]) Es1_ok
  apply edgesOk_append _ _ 16384 24576 (by rw [Es2_length]) Es2_ok
  exact Es3_ok
end

section
open GateK22SubWitness
open GateK22SubHelpers (X E J)

private def subEdges : List Nat := Es0 ++ Es1

private theorem sub_length : subEdges.length = 2^(10+4) := by
  simp only [subEdges,List.length_append,Es0_length,Es1_length]
  decide +kernel

private theorem sub_edges : edgesOk G CS 8509 X E J 0 subEdges = true := by
  unfold subEdges
  apply edgesOk_append _ _ 0 8192 (by rw [Es0_length]) Es0_ok
  exact Es1_ok
end

/-- Every Shield point on the original B22 gate, with each helper strictly below its original buyer. -/
theorem supports (t : Nat) (sh : Shield (1486297001746+1761205026816*t)) :
    Supports old (1486297001746+1761205026816*t) (old (1486297001746+1761205026816*t)) := by
  by_cases h : t%27 = 6
  · obtain ⟨v,rfl⟩ : ∃ v, t = 6+27*v := ⟨t/27,by omega⟩
    have eqn : 1486297001746+1761205026816*(6+27*v) = 12053527162642+47552535724032*v := by ring
    rw [eqn] at sh ⊢
    exact Axis40FactoryWitness.supports_of_edges_guarded
      (Q := fun v => Shield (12053527162642+47552535724032*v)) (s:=177147) (v:=28) (e:=30) (i1:=20) (D:=10)
      GateK22SubWitness.G GateK22SubWitness.CS subRoots
      (FactoryWitness.shield_priceAt (fun v => by omega)) (by decide +kernel) (by decide +kernel)
      GateK22SubWitness.G_dep sub_edges sub_length GateK22SubWitness.G_form0 GateK22SubWitness.G_form20
      (fun k hk v _ => GateK22SubReady.ready k hk v)
      GateK22SubWitness.G_lab0_comp GateK22SubWitness.G_lab20_comp sub_tiling sub_ok v sh
  · exact Axis40WitnessSieved.supports_of_edges_hull27
      (P := fun t => Shield (1486297001746+1761205026816*t)) (s:=6561) (v:=28) (e:=30) (i1:=6) (D:=11)
      GateK22Witness.G GateK22Witness.CS tiling GateShieldHull.hull22 6
      (FactoryWitness.shield_priceAt (fun t => by omega)) (by decide +kernel) (by decide +kernel)
      GateK22Witness.G_dep main_edges main_length GateK22Witness.G_form0 GateK22Witness.G_form6
      (fun k hk t _ => GateK22Ready.ready k hk t)
      GateK22Witness.G_lab0_comp GateK22Witness.G_lab6_comp main_tiling GateShieldHull.hull_sound_k22
      (Axis40WitnessSieved.filter_off main_filter main_ok) t ⟨sh,h⟩

end CollatzConjecture.Row314Gate22Assembly

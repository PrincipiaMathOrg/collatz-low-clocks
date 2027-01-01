import Collatz.Community.Ledger.Row314Common13EvenFirstWallets00

namespace CollatzConjecture.Row314Common13EvenFirstWallets
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

private def ids01 : List (Fin 256) := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]
private theorem checks01 : ids01.all (fun i => bought (entry i))=true := by decide +kernel

private def ids02 : List (Fin 256) := [17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32]
private theorem checks02 : ids02.all (fun i => bought (entry i))=true := by decide +kernel

private def ids03 : List (Fin 256) := [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48]
private theorem checks03 : ids03.all (fun i => bought (entry i))=true := by decide +kernel

private def ids04 : List (Fin 256) := [49,50,51,52,53,54,55,56,57,58,59,60,61,64,65,66]
private theorem checks04 : ids04.all (fun i => bought (entry i))=true := by decide +kernel

private def ids05 : List (Fin 256) := [75,76,78,79,80,84,85,102,104,105,106,110,111,113,114,115]
private theorem checks05 : ids05.all (fun i => bought (entry i))=true := by decide +kernel

private def ids06 : List (Fin 256) := [118,119,120,124,125,126,127,128,139,140,141,142,143,144,145,146]
private theorem checks06 : ids06.all (fun i => bought (entry i))=true := by decide +kernel

private def ids07 : List (Fin 256) := [147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162]
private theorem checks07 : ids07.all (fun i => bought (entry i))=true := by decide +kernel

private def ids08 : List (Fin 256) := [163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178]
private theorem checks08 : ids08.all (fun i => bought (entry i))=true := by decide +kernel

private def ids09 : List (Fin 256) := [179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194]
private theorem checks09 : ids09.all (fun i => bought (entry i))=true := by decide +kernel

private def ids10 : List (Fin 256) := [195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210]
private theorem checks10 : ids10.all (fun i => bought (entry i))=true := by decide +kernel

private def ids11 : List (Fin 256) := [211,212,213,214,215,216,217,218,223,224,225,226,248,249,250,251]
private theorem checks11 : ids11.all (fun i => bought (entry i))=true := by decide +kernel

def active : List (Fin 256) := ids00 ++ ids01 ++ ids02 ++ ids03 ++ ids04 ++ ids05 ++ ids06 ++ ids07 ++ ids08 ++ ids09 ++ ids10 ++ ids11
theorem all_checks : active.all (fun i => bought (entry i))=true := by
  simp only [active,List.all_append,checks00,checks01,checks02,checks03,checks04,checks05,checks06,checks07,checks08,checks09,checks10,checks11,Bool.and_self]
theorem count : active.length=177 := by decide +kernel
theorem raw_of_mem (i : Fin 256) (h : i ∈ active) (n : ℕ)
    (on : n%Row314Common13Phases.modulus=row.first →
      ∃ k, n/Row314Common13Phases.modulus=(entry i).first+(entry i).stride*k)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (earlier : Row314CommonRank.Below Row314CriticalOriginal.old P (Row314Common13Phases.rawBuyer row n)) :
    ThreeLowPairRank.Q P (Row314Common13Phases.rawBuyer row n) :=
  raw _ (List.all_eq_true.mp all_checks i h) n on inv earlier
theorem first (n : ℕ)
    (on : n%Row314Common13Phases.modulus=row.first → ∃ k, n/Row314Common13Phases.modulus=4988+6561*k)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (earlier : Row314CommonRank.Below Row314CriticalOriginal.old P (Row314Common13Phases.rawBuyer row n)) :
    ThreeLowPairRank.Q P (Row314Common13Phases.rawBuyer row n) := by
  apply original00 (0 : Fin 256) (by decide +kernel) n _ inv earlier
  have bounds : (entry 0).first=4988 ∧ (entry 0).stride=6561 := by decide +kernel
  simpa only [bounds.1,bounds.2] using on

#print axioms first
#print axioms count
#print axioms raw_of_mem
end CollatzConjecture.Row314Common13EvenFirstWallets

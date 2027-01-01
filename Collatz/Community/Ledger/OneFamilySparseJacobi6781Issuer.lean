import Collatz.Community.Ledger.OneFamilySparsePairTwoPoint
namespace CollatzConjecture.OneFamilySparseJacobi6781Issuer
open TriplingMersenneSupport (S chunks paperRequests)
open TriplingOneFamilySparseRequests (RequestRay)
open private readRows unpack digit from Collatz.Community.Ledger.TriplingMersenneSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
private def req : RequestRay := ⟨755839,497664,8062282,5308416⟩
private def block : ℕ × ℕ × String := (64,801919,"YyyIBg6QCA1K2RsjYXIRQCAFk4BjwXDJA0yEZCR6IyWJSHRWT4lwv-QCAVIBgOnEvj4HMxDpg-VQqrS8Oi_5owJ5XRsjYHxefE7I2RsLaS4UAJMJE_eMNNCjSEaaEGlI00IMKRRTjwoEhmGhRJCNNCD")
private theorem from_table : chunks[105]? = some block := by decide +kernel
private def chars : List Char := ['Y','y','y','I','B','g','6','Q','C','A','1','K','2','R','s','j','Y','X','I','R','Q','C','A','F','k','4','B','j','w','X','D','J','A','0','y','E','Z','C','R','6','I','y','W','J','S','H','R','W','T','4','l','w','v','-','Q','C','A','V','I','B','g','O','n','E','v','j','4','H','M','x','D','p','g','-','V','Q','q','r','S','8','O','i','_','5','o','w','J','5','X','R','s','j','Y','H','x','e','f','E','7','I','2','R','s','L','a','S','4','U','A','J','M','J','E','_','e','M','N','N','C','j','S','E','a','a','E','G','l','I','0','0','I','M','K','R','R','T','j','w','o','E','h','m','G','h','R','J','C','N','N','C','D']
private theorem block_chars : block.2.2 = String.ofList chars := rfl
private theorem folded : chars.foldr (fun c n => digit c + 64*n) 0 = 25649532476395642747667505851411684440440538918043709936900845111985329178441285154221271125841168757747287362765658681384927837364935326390903173430453460602732269464672901647329494428676953211128067279307572225864559408170718141332885368131076745110435098993634987682968 := by decide +kernel
private theorem initial_bits : unpack block.2.2 = 25649532476395642747667505851411684440440538918043709936900845111985329178441285154221271125841168757747287362765658681384927837364935326390903173430453460602732269464672901647329494428676953211128067279307572225864559408170718141332885368131076745110435098993634987682968 := by
  unfold unpack
  rw [block_chars, String.toList_ofList,folded]
private theorem decoded : (readRows 64 801919 25649532476395642747667505851411684440440538918043709936900845111985329178441285154221271125841168757747287362765658681384927837364935326390903173430453460602732269464672901647329494428676953211128067279307572225864559408170718141332885368131076745110435098993634987682968)[59]? = some req := by decide +kernel
private theorem actual_record : req ∈ readRows block.1 block.2.1 (unpack block.2.2) := by
  rw [initial_bits]
  exact List.mem_of_getElem? (i:=59) decoded

private def decode (r : ℕ × ℕ × String) : List RequestRay := readRows r.1 r.2.1 (unpack r.2.2)

private theorem row_in_chunks : req ∈ chunks.flatMap decode :=
  List.mem_flatMap.mpr ⟨block,List.mem_of_getElem? (i:=105) from_table,actual_record⟩

theorem original_row : req ∈ paperRequests := List.mem_append_right
    TriplingMersenneSupport.initialRequests row_in_chunks
private theorem stride : 0<req.parentStride := by decide
private theorem profile : TriplingOneFamilySparseRequests.parent req 4%144=10 := by decide
private theorem survives : TriplingOneFamilySparseRequests.drops
    2746495 (Nat.size 2746495) 2746495=false := by decide +kernel
theorem retained : S 29295946 :=
  TriplingOneFamilySparseRequests.sparse_of_request (fuel:=Nat.size) (rays:=paperRequests)
    (r:=req) (t:=4) original_row stride profile survives
#print axioms retained
end CollatzConjecture.OneFamilySparseJacobi6781Issuer

import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer11356
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing11356 : Filing := ⟨805887,497664,7824395530,4831838208⟩

private def donor11357 : RequestRay := ⟨805887,497664,2934148330,1811939328⟩

private theorem member11357 : donor11357 ∈ paperRequests :=
  member numericGroup11 (numericGroup11[1]'(by decide))
    (List.mem_of_getElem? (i:=11) (show verifiedPackedGroups[11]? = some numericGroup11 from rfl))
    (List.getElem_mem (n:=1) (by decide)) donor11357 27 (by decide +kernel)

private def donor11358 : RequestRay := ⟨805887,497664,3912197770,2415919104⟩

private theorem member11358 : donor11358 ∈ paperRequests :=
  member numericGroup11 (numericGroup11[1]'(by decide))
    (List.mem_of_getElem? (i:=11) (show verifiedPackedGroups[11]? = some numericGroup11 from rfl))
    (List.getElem_mem (n:=1) (by decide)) donor11358 28 (by decide +kernel)

private def donor11359 : RequestRay := ⟨805887,497664,978049450,603979776⟩

private theorem member11359 : donor11359 ∈ paperRequests :=
  member numericGroup11 (numericGroup11[1]'(by decide))
    (List.mem_of_getElem? (i:=11) (show verifiedPackedGroups[11]? = some numericGroup11 from rfl))
    (List.getElem_mem (n:=1) (by decide)) donor11359 29 (by decide +kernel)

theorem paths11356 (j : ℕ) : Paths filing11356 j := by
  let B := buyer filing11356 j
  let N := issuer filing11356 j
  have up : 9*B-1=(70419559769+43486543872*j) := by dsimp[B,buyer,filing11356];omega

  have arm0_0 : Evidence B N (7824395530+4831838208*j) (9179567+5668704*j) := contact B N 7824395530 4831838208 24 9179567 5668704 j (by decide +kernel)

  have arm0_1 : Evidence B N (805887+497664*j) (9179567+5668704*j) := contact B N 805887 497664 6 9179567 5668704 j (by decide +kernel)

  have arm1_0 : Evidence B N (70419559769+43486543872*j) (220309607+136048896*j) := contact B N 70419559769 43486543872 21 220309607 136048896 j (by decide +kernel)

  have arm1_1 : Evidence B N (26407334969+16307453952*j) (220309607+136048896*j) := contact B N 26407334969 16307453952 18 220309607 136048896 j (by decide +kernel)

  have arm1_2 : Evidence B N (2934148330+1811939328*j) (26407334969+16307453952*j) := by
    have step := earlier filing11356 donor11357 j member11357 (by decide +kernel)
    have target : 9*parent donor11357 j-1=(26407334969+16307453952*j) := by dsimp[parent,donor11357];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (2934148330+1811939328*j) (550152812+339738624*j) := contact B N 2934148330 1811939328 4 550152812 339738624 j (by decide +kernel)

  have arm1_4 : Evidence B N (3912197770+2415919104*j) (550152812+339738624*j) := contact B N 3912197770 2415919104 6 550152812 339738624 j (by decide +kernel)

  have arm1_5 : Evidence B N (3912197770+2415919104*j) (35209779929+21743271936*j) := by
    have step := earlier filing11356 donor11358 j member11358 (by decide +kernel)
    have target : 9*parent donor11358 j-1=(35209779929+21743271936*j) := by dsimp[parent,donor11358];omega
    rw [target] at step
    exact step

  have arm1_6 : Evidence B N (35209779929+21743271936*j) (65276921+40310784*j) := contact B N 35209779929 21743271936 17 65276921 40310784 j (by decide +kernel)

  have arm1_7 : Evidence B N (8802445049+5435817984*j) (65276921+40310784*j) := contact B N 8802445049 5435817984 15 65276921 40310784 j (by decide +kernel)

  have arm1_8 : Evidence B N (978049450+603979776*j) (8802445049+5435817984*j) := by
    have step := earlier filing11356 donor11359 j member11359 (by decide +kernel)
    have target : 9*parent donor11359 j-1=(8802445049+5435817984*j) := by dsimp[parent,donor11359];omega
    rw [target] at step
    exact step

  have arm1_9 : Evidence B N (978049450+603979776*j) (25184+15552*j) := contact B N 978049450 603979776 20 25184 15552 j (by decide +kernel)

  have arm1_10 : Evidence B N (25184+15552*j) 1 := interval filing11356 25184 15552 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1.flip),((((((((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4.flip).join arm1_5).join arm1_6).join arm1_7.flip).join arm1_8.flip).join arm1_9).join arm1_10)⟩

def receipts11356 : List Receipt := [
  ⟨1095431,15,1,28,20984889343,274877906944,(817736068607,10711401679872)⟩,
  ⟨76856026,17,2,32,1308719054847,2199023255552,(86059075790591,144603922678272)⟩,
  ⟨73241572,18,1,33,1662895259647,8796093022208,(54674541740543,289207845356544)⟩,
  ⟨148198955,18,2,34,3364746690559,8796093022208,(165944892480767,433811768034816)⟩,
  ⟨246633274,18,1,33,5599624429567,8796093022208,(184110753716735,289207845356544)⟩,
  ⟨345067593,18,1,33,7834502168575,8796093022208,(257591579112959,289207845356544)⟩,
  ⟨1206604422,20,1,36,24351158042623,70368744177664,(900725375814143,2602870608208896)⟩,
  ⟨1726779528,20,2,37,34849102495743,70368744177664,(1933551017614079,3904305912313344)⟩,
  ⟨2518780655,20,3,38,50832919756799,70368744177664,(4230584291348351,5856458868470016)⟩,
  ⟨3085909633,20,1,36,62278466535423,70368744177664,(2303619198604799,2602870608208896)⟩,
  ⟨7358825927,22,2,40,132011180163071,562949953421312,(8240001180615935,35138753210820096)⟩,
  ⟨8174303990,22,1,39,146640174317567,562949953421312,(6102085232527871,23425835473880064)⟩,
  ⟨23185268742,22,2,40,415924322566143,562949953421312,(25961565564055295,35138753210820096)⟩,
  ⟨24272572826,22,1,39,435429648105471,562949953421312,(18119378525526527,23425835473880064)⟩,
  ⟨24544398847,22,1,39,440305979490303,562949953421312,(18322295562898943,23425835473880064)⟩,
  ⟨30690751118,22,2,40,550566396690431,562949953421312,(34365784421687039,35138753210820096)⟩,
  ⟨2273366187,23,1,41,54376383119359,2251799813685248,(1697058766339583,70277506421640192)⟩,
  ⟨26420769441,23,1,41,631955330695167,2251799813685248,(19722998705837567,70277506421640192)⟩,
  ⟨37950819026,23,1,41,907741254123519,2251799813685248,(28330134600841727,70277506421640192)⟩,
  ⟨38222645047,23,1,41,914243029303295,2251799813685248,(28533051638214143,70277506421640192)⟩,
  ⟨49752694632,23,1,41,1190028952731647,2251799813685248,(37140187533218303,70277506421640192)⟩,
  ⟨73356445844,23,1,41,1754604349947903,2251799813685248,(54760293397971455,70277506421640192)⟩,
  ⟨105947516771,25,1,44,2252574585520127,18014398509481984,(79089397480693247,632497557794761728)⟩,
  ⟨117477566356,25,1,44,2497717628567551,18014398509481984,(87696533375697407,632497557794761728)⟩,
  ⟨535356846285,25,1,44,11382345361784831,18014398509481984,(399641744325576191,632497557794761728)⟩]

theorem checked11356 : receipts11356.all (checked filing11356)=true := by decide +kernel

theorem original11356 (k : ℕ) (hit : ∃ c ∈ receipts11356, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing11356 k) (Nat.size (issuer filing11356 k)) (issuer filing11356 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing11356 k)) : Q P (buyer filing11356 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing11356 paths11356 c (List.all_eq_true.mp checked11356 c mem) k readout inv live below
#print axioms original11356

end CollatzConjecture.OneFamilyFundedIssuer11356

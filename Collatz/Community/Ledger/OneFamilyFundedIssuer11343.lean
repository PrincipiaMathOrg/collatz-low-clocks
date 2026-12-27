import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyFundedIssuer11343
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def filing11343 : Filing := ⟨557055,497664,5408476426,4831838208⟩

private def donor11344 : RequestRay := ⟨557055,497664,2028178666,1811939328⟩

private theorem member11344 : donor11344 ∈ paperRequests :=
  member numericGroup11 (numericGroup11[1]'(by decide))
    (List.mem_of_getElem? (i:=11) (show verifiedPackedGroups[11]? = some numericGroup11 from rfl))
    (List.getElem_mem (n:=1) (by decide)) donor11344 14 (by decide +kernel)

private def donor11345 : RequestRay := ⟨557055,497664,2704238218,2415919104⟩

private theorem member11345 : donor11345 ∈ paperRequests :=
  member numericGroup11 (numericGroup11[1]'(by decide))
    (List.mem_of_getElem? (i:=11) (show verifiedPackedGroups[11]? = some numericGroup11 from rfl))
    (List.getElem_mem (n:=1) (by decide)) donor11345 15 (by decide +kernel)

private def donor11346 : RequestRay := ⟨557055,497664,676059562,603979776⟩

private theorem member11346 : donor11346 ∈ paperRequests :=
  member numericGroup11 (numericGroup11[1]'(by decide))
    (List.mem_of_getElem? (i:=11) (show verifiedPackedGroups[11]? = some numericGroup11 from rfl))
    (List.getElem_mem (n:=1) (by decide)) donor11346 16 (by decide +kernel)

theorem paths11343 (j : ℕ) : Paths filing11343 j := by
  let B := buyer filing11343 j
  let N := issuer filing11343 j
  have up : 9*B-1=(48676287833+43486543872*j) := by dsimp[B,buyer,filing11343];omega

  have arm0_0 : Evidence B N (5408476426+4831838208*j) (6345215+5668704*j) := contact B N 5408476426 4831838208 24 6345215 5668704 j (by decide +kernel)

  have arm0_1 : Evidence B N (557055+497664*j) (6345215+5668704*j) := contact B N 557055 497664 6 6345215 5668704 j (by decide +kernel)

  have arm1_0 : Evidence B N (48676287833+43486543872*j) (152285159+136048896*j) := contact B N 48676287833 43486543872 21 152285159 136048896 j (by decide +kernel)

  have arm1_1 : Evidence B N (18253607993+16307453952*j) (152285159+136048896*j) := contact B N 18253607993 16307453952 18 152285159 136048896 j (by decide +kernel)

  have arm1_2 : Evidence B N (2028178666+1811939328*j) (18253607993+16307453952*j) := by
    have step := earlier filing11343 donor11344 j member11344 (by decide +kernel)
    have target : 9*parent donor11344 j-1=(18253607993+16307453952*j) := by dsimp[parent,donor11344];omega
    rw [target] at step
    exact step

  have arm1_3 : Evidence B N (2028178666+1811939328*j) (380283500+339738624*j) := contact B N 2028178666 1811939328 4 380283500 339738624 j (by decide +kernel)

  have arm1_4 : Evidence B N (2704238218+2415919104*j) (380283500+339738624*j) := contact B N 2704238218 2415919104 6 380283500 339738624 j (by decide +kernel)

  have arm1_5 : Evidence B N (2704238218+2415919104*j) (24338143961+21743271936*j) := by
    have step := earlier filing11343 donor11345 j member11345 (by decide +kernel)
    have target : 9*parent donor11345 j-1=(24338143961+21743271936*j) := by dsimp[parent,donor11345];omega
    rw [target] at step
    exact step

  have arm1_6 : Evidence B N (24338143961+21743271936*j) (45121529+40310784*j) := contact B N 24338143961 21743271936 17 45121529 40310784 j (by decide +kernel)

  have arm1_7 : Evidence B N (6084536057+5435817984*j) (45121529+40310784*j) := contact B N 6084536057 5435817984 15 45121529 40310784 j (by decide +kernel)

  have arm1_8 : Evidence B N (676059562+603979776*j) (6084536057+5435817984*j) := by
    have step := earlier filing11343 donor11346 j member11346 (by decide +kernel)
    have target : 9*parent donor11346 j-1=(6084536057+5435817984*j) := by dsimp[parent,donor11346];omega
    rw [target] at step
    exact step

  have arm1_9 : Evidence B N (676059562+603979776*j) (17408+15552*j) := contact B N 676059562 603979776 20 17408 15552 j (by decide +kernel)

  have arm1_10 : Evidence B N (17408+15552*j) 1 := interval filing11343 17408 15552 j (by decide) (by decide) (by decide)

  apply Or.inr
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1.flip),((((((((((arm1_0.join arm1_1.flip).join arm1_2.flip).join arm1_3).join arm1_4.flip).join arm1_5).join arm1_6).join arm1_7.flip).join arm1_8.flip).join arm1_9).join arm1_10)⟩

def receipts11343 : List Receipt := [
  ⟨8269885,15,1,28,158423842815,274877906944,(6173436908543,10711401679872)⟩,
  ⟨12285945,17,2,32,209207427071,2199023255552,(13757114451455,144603922678272)⟩,
  ⟨52923030,18,1,33,1201577918463,8796093022208,(39506831038463,289207845356544)⟩,
  ⟨151357349,18,1,33,3436455657471,8796093022208,(112987656434687,289207845356544)⟩,
  ⟨266951817,18,1,33,6060941770751,8796093022208,(199278464418815,289207845356544)⟩,
  ⟨341909200,18,2,34,7762793201663,8796093022208,(382850776498175,433811768034816)⟩,
  ⟨775388455,20,3,38,15648547667967,70368744177664,(1302354857113343,5856458868470016)⟩,
  ⟨1342517433,20,1,36,27094094446591,70368744177664,(1002183894500351,2602870608208896)⟩,
  ⟨2949996623,20,1,36,59535530131455,70368744177664,(2202160679918591,2602870608208896)⟩,
  ⟨3470171729,20,2,37,70033474584575,70368744177664,(3885703973770751,3904305912313344)⟩,
  ⟨7494738938,22,2,40,134449345855487,562949953421312,(8392188958645247,35138753210820096)⟩,
  ⟨8582043022,22,1,39,153954671394815,562949953421312,(6406460788586495,23425835473880064)⟩,
  ⟨8853869043,22,1,39,158831002779647,562949953421312,(6609377825958911,23425835473880064)⟩,
  ⟨15000221314,22,2,40,269091419979775,562949953421312,(16796407816276991,35138753210820096)⟩,
  ⟨23049355732,22,2,40,413486156873727,562949953421312,(25809377786025983,35138753210820096)⟩,
  ⟨23864833795,22,1,39,428115151028223,562949953421312,(17815002969467903,23425835473880064)⟩,
  ⟨2681105219,23,1,41,64129045889023,2251799813685248,(2001434322398207,70277506421640192)⟩,
  ⟨26284856431,23,1,41,628704443105279,2251799813685248,(19621540187151359,70277506421640192)⟩,
  ⟨49344955601,23,1,41,1180276289961983,2251799813685248,(36835811977159679,70277506421640192)⟩,
  ⟨73492358855,23,1,41,1757855237537791,2251799813685248,(54861751916657663,70277506421640192)⟩,
  ⟨85022408440,23,1,41,2033641160966143,2251799813685248,(63468887811661823,70277506421640192)⟩,
  ⟨85294234461,23,1,41,2040142936145919,2251799813685248,(63671804849034239,70277506421640192)⟩,
  ⟨111712541564,25,1,44,2375146107043839,18014398509481984,(83392965428195327,632497557794761728)⟩,
  ⟨529591821493,25,1,44,11259773840261119,18014398509481984,(395338176378074111,632497557794761728)⟩,
  ⟨541121871078,25,1,44,11504916883308543,18014398509481984,(403945312273078271,632497557794761728)⟩]

theorem checked11343 : receipts11343.all (checked filing11343)=true := by decide +kernel

theorem original11343 (k : ℕ) (hit : ∃ c ∈ receipts11343, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer filing11343 k) (Nat.size (issuer filing11343 k)) (issuer filing11343 k)=false)
    (below : TriplingAgreementBelowWith V P (buyer filing11343 k)) : Q P (buyer filing11343 k) := by
  obtain ⟨c,mem,readout⟩ := hit
  exact OneFamilyIssuerPayment.original filing11343 paths11343 c (List.all_eq_true.mp checked11343 c mem) k readout inv live below
#print axioms original11343

end CollatzConjecture.OneFamilyFundedIssuer11343

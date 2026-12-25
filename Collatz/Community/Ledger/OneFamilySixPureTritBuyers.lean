import Collatz.Community.Ledger.OriginalSparseFirstFailure
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.OneFamilySixPureTritBuyers
open TriplingMersenneSupport (S)
open TriplingOneFamilySparseRequests (Q rank_at_sparse)
open OneFamilyChainEndToEnd (V S_mod_nine)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private theorem at_lift {b f a d : ℕ} (j : ℕ)
    (initial : 196609*a ≤ b) (rate : 196609*d ≤ f) :
    196609*(a+d*j) ≤ b+f*j := by
  rw [Nat.mul_add, ← Nat.mul_assoc]
  exact Nat.add_le_add initial (Nat.mul_le_mul_right j rate)

private theorem purchase (b f a d c e h k j : ℕ)
    (ticket : 0 < b ∧ 0 < a ∧ 0 < c ∧ 196609*a ≤ b ∧ 196609*d ≤ f ∧
      196609*c ≤ b ∧ 196609*e ≤ f ∧
      Row314AffineWordReplay.run h a d = some (b,f) ∧
      Row314AffineWordReplay.run k c e = some (9*b-1,9*f)) :
    OriginalSparseFirstFailure.Callback (b+f*j) := by
  obtain ⟨pb,pa,pc,al,ar,cl,cr,left,right⟩ := ticket
  intro P inv below
  have floor : b+f*j ≤ V (b+f*j) := by
    unfold V TriplingOneFamilySparseRequests.rank
    split <;> omega
  have earlier (z : ℕ) (pos : 0 < z) (live : S z) (less : z < b+f*j) : Q P z := by
    apply below z pos (S_mod_nine live)
    rw [show V z = z from rank_at_sparse live]
    exact less.trans_le floor
  have root (z : ℕ) (pos : 0 < z) (fee : 196609*z ≤ b+f*j) : P z ↔ P 1 :=
    OriginalSparseFirstFailure.paid_of_earlier inv (B:=b+f*j) earlier pos fee
  have l := OneFamilyComponentMinimum.label_iterate inv h (a+d*j)
  have u := OneFamilyComponentMinimum.label_iterate inv k (c+e*j)
  rw [Row314AffineWordReplay.sound h a d b f left j] at l
  rw [Row314AffineWordReplay.sound k c e (9*b-1) (9*f) right j] at u
  have reindex : 9*(b+f*j)-1 = (9*b-1)+(9*f)*j := by
    rw [Nat.mul_add, ← Nat.mul_assoc]
    omega
  rw [← reindex] at u
  have lo := l.symm.trans (root (a+d*j) (by omega) (at_lift j al ar))
  have hi := u.symm.trans (root (c+e*j) (by omega) (at_lift j cl cr))
  exact lo.trans hi.symm

/-- Original row 75, cofactor 20673912366310843984582 modulo 3^47. -/
theorem row75 (j : ℕ) : OriginalSparseFirstFailure.Callback
    (1910026+1179648*(20673912366310843984582+26588814358957503287787*j)) := by
  have reindex : 1910026+1179648*(20673912366310843984582+26588814358957503287787*j) = 24387939375093854484726097162+31365441680915500838431358976*j := by omega
  rw [reindex]
  exact purchase 24387939375093854484726097162 31365441680915500838431358976 117498782169575140098047 151115727451828646838272 99139597455579024457727 127503895037480420769792 60 55 j (by decide +kernel)

/-- Original row 76, cofactor 698045540968080027942688 modulo 3^50. -/
theorem row76 (j : ℕ) : OriginalSparseFirstFailure.Callback
    (2865034+1769472*(698045540968080027942688+717897987691852588770249*j)) := by
  have reindex : 2865034+1769472*(698045540968080027942688+717897987691852588770249*j) = 1235172039467870503203806885770+1270300388077077783956470038528*j := by omega
  rw [reindex]
  exact purchase 1235172039467870503203806885770 1270300388077077783956470038528 5950941905145139443007487 6120186961799060196950016 4701978789250480547561471 4835703278458516698824704 60 66 j (by decide +kernel)

/-- Original row 11356, cofactor 27224189069238009882190 modulo 3^49. -/
theorem row11356 (j : ℕ) : OriginalSparseFirstFailure.Callback
    (7824395530+4831838208*(27224189069238009882190+239299329230617529590083*j)) := by
  have reindex : 7824395530+4831838208*(27224189069238009882190+239299329230617529590083*j) = 131542876926560173594655045111050+1156255642125269022907933617291264*j := by omega
  rw [reindex]
  exact purchase 131542876926560173594655045111050 1156255642125269022907933617291264 563343220296383142308085759 4951760157141521099596496896 475320842125073276322447359 4178047632588158427784544256 63 58 j (by decide +kernel)

/-- Original row 11357, cofactor 1951633365124250930033296 modulo 3^51. -/
theorem row11357 (j : ℕ) : OriginalSparseFirstFailure.Callback
    (2934148330+1811939328*(1951633365124250930033296+2153693963075557766310747*j)) := by
  have reindex : 2934148330+1811939328*(1951633365124250930033296+2153693963075557766310747*j) = 3536241248105613866667908306013418+3902362792172782952314275958358016*j := by omega
  rw [reindex]
  exact purchase 3536241248105613866667908306013418 3902362792172782952314275958358016 17948734601028836771663708159 19807040628566084398385987584 15144244819618081026091253759 16712190530352633711138177024 68 63 j (by decide +kernel)

/-- Original row 11358, cofactor 12825288330626408914963 modulo 3^47. -/
theorem row11358 (j : ℕ) : OriginalSparseFirstFailure.Callback
    (3912197770+2415919104*(12825288330626408914963+26588814358957503287787*j)) := by
  have reindex : 3912197770+2415919104*(12825288330626408914963+26588814358957503287787*j) = 30984859092268609584578935350922+64236424562514945717107423182848*j := by omega
  rw [reindex]
  exact purchase 30984859092268609584578935350922 64236424562514945717107423182848 149282116584047735618928639 309485009821345068724781056 125956785867790276928471039 261127977036759901736534016 60 55 j (by decide +kernel)

/-- Original row 11359, cofactor 1603785410728297508673523 modulo 3^51. -/
theorem row11359 (j : ℕ) : OriginalSparseFirstFailure.Callback
    (978049450+603979776*(1603785410728297508673523+2153693963075557766310747*j)) := by
  have reindex : 978049450+603979776*(1603785410728297508673523+2153693963075557766310747*j) = 968653953123745126149993456720298+1300787597390927650771425319452672*j := by omega
  rw [reindex]
  exact purchase 968653953123745126149993456720298 1300787597390927650771425319452672 3937682536824570762774970367 5287841534994388010164813824 3687413733615327353526812671 4951760157141521099596496896 55 66 j (by decide +kernel)

#print axioms row75
#print axioms row76
#print axioms row11356
#print axioms row11357
#print axioms row11358
#print axioms row11359
end CollatzConjecture.OneFamilySixPureTritBuyers

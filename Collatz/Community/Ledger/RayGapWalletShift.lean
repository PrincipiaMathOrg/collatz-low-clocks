import Collatz.Community.Ledger.RayGapWallet
/-! # Two more whole h=2 residues paid at the unchanged buyer (part lean-fa3520f74d96)

`RayGapWallet.support` pays the original-weight comparison at
`b(v) = 48158230212370 + 169075682574336 v` for every `v = 1465 mod 32768`, through two Interior
helpers `A`, `D` and the contacts `T^48 B = T^69 A`, `T^69 (9A-1) = T^75 (9D-1)`,
`T^75 D = T^48 (9B-1)`.

Shift by `k/8` of a period: `B_k z = B (z + k/8)`, and similarly `A_k`, `D_k`, all with the same
slopes. The outer contacts persist for every `k`. The middle contact persists exactly for
`k = 3` (`v = 13753 mod 32768`, `t = 1 mod 16`) and `k = 7` (`v = 30137 mod 32768`,
`t = 9 mod 16`). That is the arithmetic of n-9cfd163856. For both, the shifted helpers carry the same
Interior receipts (`b124416_106674Path[4]`, `b41472_31204Path[0]`) and stay `ordinary` against
the ray-eighth buyer, and `B_k` is still a direct ray-40 Shield with `B_k % 18345885696 = 280260370`.
So the proof of `RayGapWallet` replays verbatim, with no catalogue hypothesis.

Results: `Three.support`, `Seven.support` (whole progressions) and `Three.negative`,
`Seven.negative` (stated on the chart parameter `v` with `27x+1 = 2048t`). -/
namespace CollatzConjecture.RayGapWalletShift
open ThreeLowPairRank (Q)
open Row314CommonRank (Below)
open Row314BinaryJoin (matchLabels)
open RayEighthTicket (Ready interior)
open RayEighthClass3889 (cost Mark)
open RayFortyClass1841 (stock)
open Row314TwoFamilyIndependentFootprints (Shield)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxHeartbeats 18000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 4096

namespace Three

abbrev B (z : ℕ) := 2325346020675055378+5540271966595842048*z
abbrev A (z : ℕ) := 6689443152195791036722+15937986879685052596224*z
abbrev D (z : ℕ) := 1284373085221591287482674+3060093480899530098475008*z

theorem smallA : Ready 6689443152195791036722 15937986879685052596224 :=
  interior .b124416_106674Path 4 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)

theorem smallD : Ready 1284373085221591287482674 3060093480899530098475008 :=
  interior .b41472_31204Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)

theorem path {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (left : Q P (A z)) (right : Q P (D z)) : Q P (B z) := by
  have x : P (B z) ↔ P (A z) :=
    matchLabels inv (i:=48) (j:=69) (by decide +kernel) z
  have y : P (9*A z-1) ↔ P (9*D z-1) := by
    rw [show 9*A z-1=60204988369762119330497+143441881917165473366016*z by unfold A;omega,
      show 9*D z-1=11559357766994321587344065+27540841328095770886275072*z by unfold D;omega]
    exact matchLabels inv (i:=69) (j:=75) (by decide +kernel) z
  have w : P (D z) ↔ P (9*B z-1) := by
    rw [show 9*B z-1=20928114186075498401+49862447699362578432*z by unfold B;omega]
    exact matchLabels inv (i:=75) (j:=48) (by decide +kernel) z
  exact x.trans (left.trans (y.trans (right.symm.trans w)))

theorem buyer (extra : ℕ → Prop) (z : ℕ) :
    cost extra (B z)=Row314CostedPointed.K*(2^30*B z) := by
  classical
  have clear : ¬Mark extra (B z) := by
    rintro ⟨_,_,_,_,_,⟨_,_,used,_⟩,_⟩
    exact RayFortyOneChart.terminals RayFortyOneChart.safe used
      (m:=18345885696) (r:=280260370) (by decide +kernel) (by unfold B;omega)
  have sh : Shield (B z) := by
    rw [show B z=27023769890578+21134460321792*(110025+262144*z) by unfold B;ring]
    exact Row314CarrySixShield.direct (Row314RepriceLower.DirectImages.ray40 _)
  have sc : stock (B z)=2^30*B z := shield_stock (by unfold B;omega) sh
  exact (Row314CostlyTerminalLift.at_retained clear).trans
    (congrArg (fun x => Row314CostedPointed.K*x) sc)

theorem all_extra {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (extra : ℕ → Prop) (z : ℕ) (below : Below (cost extra) P (B z)) : Q P (B z) := by
  have le : cost extra (RayEighthLabelGraph.B z) ≤ cost extra (B z) := by
    rw [RayEighthClass3889.buyer,buyer]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by unfold RayEighthLabelGraph.B B;omega))
  have pay {d : ℕ} (h : RayEighthGraphBook.Valid z d) : Q P d := by
    obtain ⟨pos,unit,lt⟩:=RayEighthClass3889.wallet extra h
    exact below d pos unit (lt.trans_le le)
  exact path inv z (pay (smallA z)) (pay (smallD z))

/-- The original-weight comparison on the whole residue `v = 13753 mod 32768`. -/
theorem support (z : ℕ) : ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) →
    Below Row314CrossedFloorBatchCriterion.weight P (B z) → Q P (B z) :=
  fun _ inv => all_extra inv Extra z

theorem chart (v : ℕ) (h : v%32768=13753) :
    48158230212370+169075682574336*v=B (v/32768) := by
  unfold B
  omega

theorem index {v t : ℕ} (eq : 27*(8938342108+31381059609*v)+1=2048*t) (h : t%16=1) :
    v%32768=13753 := by
  have ht : 16*(t/16)+1=t := by
    have d := Nat.div_add_mod t 16
    rw [h] at d
    exact d
  generalize t/16=q at ht
  subst ht
  have e2 : v+32768*(589414790413*v+167884422980)=13753+32768*(22795*q+2849) := by
    have e : 1465+22795*(27*(8938342108+31381059609*v)+2049) =
        v+32768*(589414790413*v+167884422980) := by ring
    have f : 27*(8938342108+31381059609*v)+2049=32768*q+4096 := by
      rw [show 27*(8938342108+31381059609*v)+2049=(27*(8938342108+31381059609*v)+1)+2048 by ring,
        eq]
      ring
    rw [← e, f]
    ring
  calc v%32768 = (v+32768*(589414790413*v+167884422980))%32768 :=
        (Nat.add_mul_mod_self_left v 32768 _).symm
    _ = (13753+32768*(22795*q+2849))%32768 := by rw [e2]
    _ = 13753 := by rw [Nat.add_mul_mod_self_left]

theorem negative {v t : ℕ} (eq : 27*(8938342108+31381059609*v)+1=2048*t)
    (h : t%16=1) (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    let b:=48158230212370+169075682574336*v
    Below Row314CrossedFloorBatchCriterion.weight P b → Q P b := by
  intro b
  have hb : b=B (v/32768) := chart v (index eq h)
  rw [hb]
  exact support _ P inv

end Three

namespace Seven

abbrev B (z : ℕ) := 5095482003972976402+5540271966595842048*z
abbrev A (z : ℕ) := 14658436592038317334834+15937986879685052596224*z
abbrev D (z : ℕ) := 2814419825671356336720178+3060093480899530098475008*z

theorem smallA : Ready 14658436592038317334834 15937986879685052596224 :=
  interior .b124416_106674Path 4 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)

theorem smallD : Ready 2814419825671356336720178 3060093480899530098475008 :=
  interior .b41472_31204Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)

theorem path {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (left : Q P (A z)) (right : Q P (D z)) : Q P (B z) := by
  have x : P (B z) ↔ P (A z) :=
    matchLabels inv (i:=48) (j:=69) (by decide +kernel) z
  have y : P (9*A z-1) ↔ P (9*D z-1) := by
    rw [show 9*A z-1=131925929328344856013505+143441881917165473366016*z by unfold A;omega,
      show 9*D z-1=25329778431042207030481601+27540841328095770886275072*z by unfold D;omega]
    exact matchLabels inv (i:=69) (j:=75) (by decide +kernel) z
  have w : P (D z) ↔ P (9*B z-1) := by
    rw [show 9*B z-1=45859338035756787617+49862447699362578432*z by unfold B;omega]
    exact matchLabels inv (i:=75) (j:=48) (by decide +kernel) z
  exact x.trans (left.trans (y.trans (right.symm.trans w)))

theorem buyer (extra : ℕ → Prop) (z : ℕ) :
    cost extra (B z)=Row314CostedPointed.K*(2^30*B z) := by
  classical
  have clear : ¬Mark extra (B z) := by
    rintro ⟨_,_,_,_,_,⟨_,_,used,_⟩,_⟩
    exact RayFortyOneChart.terminals RayFortyOneChart.safe used
      (m:=18345885696) (r:=280260370) (by decide +kernel) (by unfold B;omega)
  have sh : Shield (B z) := by
    rw [show B z=27023769890578+21134460321792*(241097+262144*z) by unfold B;ring]
    exact Row314CarrySixShield.direct (Row314RepriceLower.DirectImages.ray40 _)
  have sc : stock (B z)=2^30*B z := shield_stock (by unfold B;omega) sh
  exact (Row314CostlyTerminalLift.at_retained clear).trans
    (congrArg (fun x => Row314CostedPointed.K*x) sc)

theorem all_extra {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (extra : ℕ → Prop) (z : ℕ) (below : Below (cost extra) P (B z)) : Q P (B z) := by
  have le : cost extra (RayEighthLabelGraph.B z) ≤ cost extra (B z) := by
    rw [RayEighthClass3889.buyer,buyer]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by unfold RayEighthLabelGraph.B B;omega))
  have pay {d : ℕ} (h : RayEighthGraphBook.Valid z d) : Q P d := by
    obtain ⟨pos,unit,lt⟩:=RayEighthClass3889.wallet extra h
    exact below d pos unit (lt.trans_le le)
  exact path inv z (pay (smallA z)) (pay (smallD z))

/-- The original-weight comparison on the whole residue `v = 30137 mod 32768`. -/
theorem support (z : ℕ) : ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) →
    Below Row314CrossedFloorBatchCriterion.weight P (B z) → Q P (B z) :=
  fun _ inv => all_extra inv Extra z

theorem chart (v : ℕ) (h : v%32768=30137) :
    48158230212370+169075682574336*v=B (v/32768) := by
  unfold B
  omega

theorem index {v t : ℕ} (eq : 27*(8938342108+31381059609*v)+1=2048*t) (h : t%16=9) :
    v%32768=30137 := by
  have ht : 16*(t/16)+9=t := by
    have d := Nat.div_add_mod t 16
    rw [h] at d
    exact d
  generalize t/16=q at ht
  subst ht
  have e2 : v+32768*(589414790413*v+167884422980)=30137+32768*(22795*q+14246) := by
    have e : 1465+22795*(27*(8938342108+31381059609*v)+2049) =
        v+32768*(589414790413*v+167884422980) := by ring
    have f : 27*(8938342108+31381059609*v)+2049=32768*q+20480 := by
      rw [show 27*(8938342108+31381059609*v)+2049=(27*(8938342108+31381059609*v)+1)+2048 by ring,
        eq]
      ring
    rw [← e, f]
    ring
  calc v%32768 = (v+32768*(589414790413*v+167884422980))%32768 :=
        (Nat.add_mul_mod_self_left v 32768 _).symm
    _ = (30137+32768*(22795*q+14246))%32768 := by rw [e2]
    _ = 30137 := by rw [Nat.add_mul_mod_self_left]

theorem negative {v t : ℕ} (eq : 27*(8938342108+31381059609*v)+1=2048*t)
    (h : t%16=9) (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    let b:=48158230212370+169075682574336*v
    Below Row314CrossedFloorBatchCriterion.weight P b → Q P b := by
  intro b
  have hb : b=B (v/32768) := chart v (index eq h)
  rw [hb]
  exact support _ P inv

end Seven

/-- Together with `RayGapWallet.negative` (`t = 15 mod 16`): the original-weight comparison at
`b(v)` on the three odd-`t` residues `t ≡ 15, 1, 9 (mod 16)` of the exact h=2 chart. -/
theorem negative_three {v t : ℕ} (eq : 27*(8938342108+31381059609*v)+1=2048*t)
    (h : t%16=15 ∨ t%16=1 ∨ t%16=9) (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    let b:=48158230212370+169075682574336*v
    Below Row314CrossedFloorBatchCriterion.weight P b → Q P b := by
  rcases h with h|h|h
  · have d : t+1=16*(t/16+1) := by
      have m := Nat.div_add_mod t 16
      rw [h] at m
      generalize t/16=q at m ⊢
      subst m
      ring
    exact RayGapWallet.negative eq ⟨t/16+1,d⟩ P inv
  · exact Three.negative eq h P inv
  · exact Seven.negative eq h P inv

#print axioms Three.support
#print axioms Three.negative
#print axioms Seven.support
#print axioms Seven.negative
#print axioms negative_three
end CollatzConjecture.RayGapWalletShift

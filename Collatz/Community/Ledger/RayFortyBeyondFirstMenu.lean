import Mathlib.Data.Nat.ModEq
import Collatz.Community.Ledger.RayFortyWholeTail
namespace CollatzConjecture.RayFortyBeyondFirstMenu
open Row314CommonRank (Below)
open RayFortyPaidDoors (x b)
open FifthBatchPhysical (cost)
open ThreeLowPairRank (Q)
open Row314LocalizedFootprints (LowDonors)
open private door affordable endvalue follow_label from Collatz.Community.Ledger.RayFortyWholeTail
set_option maxHeartbeats 8000000
set_option maxRecDepth 36000
set_option exponentiation.threshold 2048
private abbrev donor (t : ℕ) := 26535484201822151986+20752587082923245568*t
private theorem floor (t : ℕ) : Row314StratifiedPrice.Floor LowDonors (donor t) := by
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b41472_28338,.b41472_28338Path,Row314JointInterior.b41472_28338[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (26535484201822151986+20752587082923245568*t)%603979776=1620665650%603979776
  omega
theorem paid {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (extra : ℕ → Prop) (u : ℕ)
    (below : Below (cost extra) P (b (2066241023243409176+2^61*u))) :
    Q P (b (2066241023243409176+2^61*u)) := by
  let t:=2066241023243409176+2^61*u
  obtain ⟨left,_,_,right⟩:=RayFortyPaidDoors.labels inv extra t below
  have extraDoor := affordable extra t (donor t) (by unfold donor;omega) (by unfold donor;omega)
    (by unfold Row314OwnThreeFourFive.Raised donor;omega) (floor t) (by unfold donor b;omega) below
  have link := door inv ⟨26535484201822151986,20752587082923245568⟩ ⟨361131095294,282429536481⟩ ⟨87754856156201,68630377364883⟩ 61 t
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) extraDoor
  change P (361131095294+282429536481*t) ↔ P (87754856156201+68630377364883*t) at link
  rw [show 9*x t-1=361131095294+282429536481*t by unfold x;omega] at right
  have r0 : shortcutStep^[61] (40125677255+31381059609*t)=37986259212384483284837920451+42391158275216203514294433201*u := by
    rw [show 40125677255+31381059609*t=64840832716962577908559249439+72359796921130866126794784768*u by unfold t;ring]
    exact endvalue ⟨64840832716962577908559249439,72359796921130866126794784768⟩ ⟨37986259212384483284837920451,42391158275216203514294433201⟩ 61 u (by decide) (by decide +kernel)
  have r1 : shortcutStep^[61] (87754856156201+68630377364883*t)=37986259212384483284837920451+42391158275216203514294433201*u := by
    rw [show 87754856156201+68630377364883*t=141806901151997157886019078522609+158250875866513204219300194287616*u by unfold t;ring]
    exact endvalue ⟨141806901151997157886019078522609,158250875866513204219300194287616⟩ ⟨37986259212384483284837920451,42391158275216203514294433201⟩ 61 u (by decide) (by decide +kernel)
  have al:=follow_label inv 61 (x t)
  change P (x t) ↔ P (shortcutStep^[61] (40125677255+31381059609*t)) at al
  have ar:=follow_label inv 61 (87754856156201+68630377364883*t)
  rw [r0] at al
  rw [r1] at ar
  exact left.trans (al.trans (ar.symm.trans (link.symm.trans right.symm)))
private theorem recover_address (c d z m r t w : ℕ) (cop : Nat.Coprime m d)
    (sample : Nat.ModEq m (c + d * r) z) (small : r < m) (h : c + d * t = z + m * w) :
    t=r+m*(t/m) := by
  have phase : Nat.ModEq m (c+d*t) z := by
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have mul := Nat.ModEq.add_left_cancel' c (phase.trans sample.symm)
  have same := Nat.ModEq.cancel_left_of_coprime cop mul
  change t%m=r%m at same
  rw [Nat.mod_eq_of_lt small] at same
  calc t = t%m+m*(t/m) := (Nat.mod_add_div t m).symm
       _ = r+m*(t/m) := by rw [same]

theorem address32 {t w : ℕ} (eq : x t=0+2^32*w) : t=2842015265+2^32*(t/2^32) := by
  exact recover_address 40125677255 31381059609 0 (2^32) 2842015265 t w
    (by decide +kernel) (by decide +kernel) (by decide +kernel) eq

theorem address65 {t w : ℕ} (eq : x t=0+2^65*w) : t=21867814926590260769+2^65*(t/2^65) := by
  exact recover_address 40125677255 31381059609 0 (2^65) 21867814926590260769 t w
    (by decide +kernel) (by decide +kernel) (by decide +kernel) eq

theorem address61 {t w : ℕ} (eq : x t=31+2^61*w) : t=2066241023243409176+2^61*(t/2^61) := by
  exact recover_address 40125677255 31381059609 31 (2^61) 2066241023243409176 t w
    (by decide +kernel) (by decide +kernel) (by decide +kernel) eq

#print axioms paid
#print axioms address32
#print axioms address65
#print axioms address61
end CollatzConjecture.RayFortyBeyondFirstMenu

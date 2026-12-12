import Collatz.Community.Ledger.OneFamilyThirdOrdinarySources

namespace CollatzConjecture.OneFamilyOwnerAnchor
open Function
open private run transport from Collatz.Community.Ledger.OneFamilyThirdOrdinarySources
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

abbrev owner (m : ℕ) := 76211539649138025927327 + 86162309624498535530496*m
abbrev rowStart (m : ℕ) := 80288700206499319495455 + 90771815900706276114432*m
abbrev anchor (m : ℕ) := 83619938584277113228935 + 94538006609626678356576*m

def Omitted (x : ℕ) : Prop := ∃ m, x=owner m ∨ x=rowStart m

theorem meetings (m : ℕ) :
    shortcutStep^[54] (owner m)=shortcutStep^[5] (anchor m) ∧
    shortcutStep^[62] (rowStart m)=shortcutStep^[5] (anchor m) := by
  let b := 211662969541451442860744
  let d := 239299329230617529590083
  have z : shortcutStep^[5] (anchor m)=b+d*m :=
    run 5 83619938584277113228935 94538006609626678356576 b d m
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨(run 54 76211539649138025927327 86162309624498535530496 b d m
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans z.symm,
    (run 62 80288700206499319495455 90771815900706276114432 b d m
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans z.symm⟩

theorem labels {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) {x m : ℕ}
    (hit : x=owner m ∨ x=rowStart m) : P x ↔ P (anchor m) := by
  rcases hit with rfl|rfl
  · have h := transport hp 54 (owner m)
    rw [(meetings m).1] at h
    exact h.trans (transport hp 5 _).symm
  · have h := transport hp 62 (rowStart m)
    rw [(meetings m).2] at h
    exact h.trans (transport hp 5 _).symm

theorem unit_outside {x : ℕ} (unit : x%3≠0) : ¬ Omitted x := by
  rintro ⟨m,rfl|rfl⟩ <;> dsimp [owner,rowStart] at * <;> omega

theorem anchor_outside (m : ℕ) : ¬ Omitted (anchor m) := by
  rintro ⟨k,h|h⟩ <;> have eq := congrArg (fun y => y%9) h <;>
    dsimp [anchor,owner,rowStart] at eq <;> omega

theorem prices {x m : ℕ} (hit : x=owner m ∨ x=rowStart m) :
    0<anchor m ∧ anchor m<2*x ∧ 2*anchor m<3*x+1 := by
  rcases hit with rfl|rfl <;> dsimp [owner,rowStart,anchor] <;> omega

#print axioms meetings
#print axioms labels
#print axioms anchor_outside
#print axioms prices
end CollatzConjecture.OneFamilyOwnerAnchor

import Collatz.Community.Ledger.Row314BinaryJoin
/-! Affine comparison graph for the variable-clock cover of n-9b289ae6e0.
Each edge is paid at the same buyer. No intermediate buyer supplies Below. -/
namespace CollatzConjecture.HOneBoundaryLabelGraph
open Row314BinaryJoin (Port Good matchLabels)
open Original54HeightOneBook (pair)
set_option maxHeartbeats 12000000
set_option maxRecDepth 40000

abbrev B (z : ℕ) := 68078103705866386+69331597085638656*z
abbrev U (x : ℕ) := 9*x-1
def arm (u : Bool) (x : ℕ) := if u then U x else x
def times (u : Bool) (s : ℕ) := if u then 9*s else s
def X (P : ℕ → Prop) (side : Bool) (z : ℕ) := P (arm side (B z))
def Need (P H : ℕ → Prop) (a s : ℕ) : Prop :=
  ∀ z, H z → (P (a+s*z) ↔ P (U (a+s*z)))
def Reach (P H : ℕ → Prop) (side : Bool) (e : Port) : Prop :=
  ∀ z, H z → (X P side z ↔ P (e.a+e.s*z))

theorem port {P H : ℕ → Prop} {side : Bool} {a s : ℕ}
    (h : Reach P H side ⟨0,1,a,s⟩) : Good P H (X P side) ⟨0,1,a,s⟩ := by
  intro m
  simpa only [Nat.one_mul,Nat.zero_add] using h m

private theorem expand (u : Bool) {a : ℕ} (pos : 0<a) (s z : ℕ) :
    arm u (a+s*z)=arm u a+times u s*z := by
  cases u
  · rfl
  simp only [arm,times,U,ite_true]
  rw [Nat.mul_add,←Nat.mul_assoc];omega

theorem root {P H : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (side : Bool) (e : Port)
    (ok : pair 29 0 (arm side 68078103705866386) e.a (times side 69331597085638656) e.s) :
    Reach P H side e := by
  intro z _
  have h:=matchLabels inv ok z
  rw [←expand side (by decide)] at h
  exact h

def joins (a s : ℕ) (u : Bool) (j : ℕ) (e f : Port) : Prop :=
  0<a ∧ pair j 0 (arm u a) e.a (times u s) e.s ∧
        pair j 0 (arm (!u) a) f.a (times (!u) s) f.s
instance (a s : ℕ) (u : Bool) (j : ℕ) (e f : Port) : Decidable (joins a s u j e f) := by
  unfold joins;infer_instance

theorem hop {P H : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {side : Bool} {e : Port} {a s : ℕ} (u : Bool) (j : ℕ) (f : Port)
    (prior : Reach P H side e) (paid : Need P H a s) (ok : joins a s u j e f) :
    Reach P H side f := by
  intro z hz
  obtain ⟨pos,le,ri⟩:=ok
  have l:=matchLabels inv le z
  have r:=matchLabels inv ri z
  rw [←expand u pos] at l
  rw [←expand (!u) pos] at r
  have bridge : P (arm u (a+s*z)) ↔ P (arm (!u) (a+s*z)) := by
    cases u
    · exact paid z hz
    · exact (paid z hz).symm
  exact (prior z hz).trans (l.symm.trans (bridge.trans r))

#print axioms port
#print axioms root
#print axioms hop
end CollatzConjecture.HOneBoundaryLabelGraph

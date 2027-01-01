import Collatz.Ledger.PowerHarmonic

/-!
# Transfer summable exceptional sets through comparison trees

These statements apply both to the directional checker and to walks
using either orientation. The checker forces all call slopes to be
positive. The arithmetic bound on a call is unnecessary here.
-/
namespace CollatzConjecture.PowerHarmonicRule
open PowerHarmonic (Thin Image)
open PowerPairTransfer
open PowerPairTrace (Uses)
open PowerPairDirected (verify path)
open PowerPairMultiplicity (positive)
open ThreeHeightSixGateCertificates (Form value endpoint)
set_option maxHeartbeats 48000000
set_option maxRecDepth 64000

variable {p q P : ℕ → Prop} {f b x y : Form} {t : Tree} {cs : List Call}
  {S : Plan} {A : Pair} {c : Call}

def Proper : Tree → Prop
  | .leaf _ l => ∀ c∈l, 0<c.index.slope
  | .node a b c => Proper a ∧ Proper b ∧ Proper c

theorem both (left : 0<A.left.slope) (right : 0<A.right.slope)
    (u : 0<x.slope) (ok : walk A b x cs y=true) (h : c∈cs) : 0<c.index.slope := by
  induction cs generalizing x with
  | nil => simp at h
  | cons a l ih =>
    rw [walk] at ok
    obtain ⟨w,v⟩:=Bool.and_eq_true_iff.mp ok
    have eq : x=startAt A a := of_decide_eq_true (Bool.and_eq_true_iff.mp w).2
    have pay : fits b a := of_decide_eq_true (Bool.and_eq_true_iff.mp w).1
    have pos : 0<a.index.slope := by
      by_contra! bad
      have z : a.index.slope=0 := by omega
      rw [eq] at u
      simp [startAt,atEnd,endpoint,substitute,z] at u
    rcases List.mem_cons.mp h with rfl|m
    · exact pos
    apply ih _ v m
    unfold stopAt
    exact positive (by split <;> assumption) pos pay.2.2.2

theorem undirected (l : 0<S.source.left.slope) (a : 0<S.target.left.slope)
    (b : 0<S.target.right.slope) (h : 0<f.slope) (ok : check S f t=true) :
    Proper t := by
  induction t generalizing f with
  | leaf k cs =>
    have step : success S f k cs=true := ok
    unfold success at step
    obtain ⟨v,w⟩:=Bool.and_eq_true_iff.mp step
    intro c m
    exact both a b (positive l h (k:=k) (of_decide_eq_true v)) w m
  | node x y z i j k =>
    simp only [check,Bool.and_eq_true_iff] at ok
    have g (r : ℕ) : 0<(child f r).slope := Nat.mul_pos (by decide : 0<3) h
    exact ⟨i (g 0) ok.1.1,j (g 1) ok.1.2,k (g 2) ok.2⟩

theorem directed (l : 0<S.source.left.slope) (b : 0<S.target.right.slope)
    (h : 0<f.slope) (ok : verify S f t=true) : Proper t := by
  induction t generalizing f with
  | leaf k cs =>
    have step : PowerPairDirected.pass S f k cs=true := ok
    unfold PowerPairDirected.pass at step
    obtain ⟨v,w⟩:=Bool.and_eq_true_iff.mp step
    intro c m
    exact PowerPairMultiplicity.slope b (positive l h (k:=k) (of_decide_eq_true v)) w m
  | node x y z i j k =>
    simp only [verify,Bool.and_eq_true_iff] at ok
    have g (r : ℕ) : 0<(child f r).slope := Nat.mul_pos (by decide : 0<3) h
    exact ⟨i (g 0) ok.1.1,j (g 1) ok.1.2,k (g 2) ok.2⟩

theorem positions (s : Thin p) (h : ∀ c∈cs, 0<c.index.slope) :
    Thin (fun i => ∃ c∈cs, p (value c.index i)) := by
  induction cs with
  | nil => exact Thin.zero (by simp)
  | cons c l ih =>
    have a:=s.pull (f:=c.index) (h c (List.mem_cons_self ..))
    have b:=ih (fun y m => h y (List.mem_cons_of_mem _ m))
    apply (a.union b).mono
    rintro i ⟨y,m,w⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact .inl w
    exact .inr ⟨_,m,w⟩

theorem trace (h : 0<f.slope) (ok : Proper t) (s : Thin p) :
    Thin (fun i => ∃ j, Uses f i j t ∧ p j) := by
  induction t generalizing f with
  | leaf k cs =>
    have u : ∀ c∈cs, 0<c.index.slope := ok
    apply ((positions s u).push h).mono
    rintro i ⟨j,⟨n,rfl,c,m,rfl⟩,d⟩
    exact ⟨n,rfl,c,m,d⟩
  | node x y z i j k =>
    rw [Proper] at ok
    have g (r : ℕ) : 0<(child f r).slope := Nat.mul_pos (by decide : 0<3) h
    have a:=i (g 0) ok.1
    have b:=j (g 1) ok.2.1
    have c:=k (g 2) ok.2.2
    apply (a.union (b.union c)).mono
    rintro n ⟨d,w,z⟩
    rw [Uses] at w
    rcases w with w|w|w
    · exact .inl ⟨d,w,z⟩
    · exact .inr (.inl ⟨d,w,z⟩)
    exact .inr (.inr ⟨d,w,z⟩)

theorem step (inv : Inv P) (l : 0<S.source.left.slope) (a : 0<S.target.left.slope)
    (b : 0<S.target.right.slope) (ok : check S ⟨0,1⟩ t=true)
    (s : Thin (fun i => ¬Test S.target P i)) :
    Thin (fun i => ¬Test S.source P i) := by
  have g : 0 < (⟨0,1⟩ : Form).slope := by decide
  apply (trace g (undirected l a b g ok) s).mono
  intro i h
  have z:=PowerPairTrace.failure inv ok i
  rw [show value ⟨0,1⟩ i=i by unfold value;simp] at z
  obtain ⟨j,u,_,_,m⟩:=z h
  exact ⟨j,u,m⟩

#print axioms both
#print axioms undirected
#print axioms directed
#print axioms positions
#print axioms trace
#print axioms step
end CollatzConjecture.PowerHarmonicRule

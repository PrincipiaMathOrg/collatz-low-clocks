import Mathlib
namespace CollatzConjecture.MixedCheckpointE10

abbrev Ray := Nat × Nat
private def val (x : Ray) (t : Nat) := x.1+x.2*t
private def mapRay (s x : Ray) : Ray := (s.1*x.1+s.2,s.1*x.2)
private def inverseRay (s x : Ray) : Ray := ((x.1-s.2)/s.1,x.2/s.1)
private theorem eval_map (s x : Ray) (t : Nat) :
    val (mapRay s x) t = s.1*val x t+s.2 := by
  simp [val,mapRay,Nat.mul_add,Nat.mul_assoc]; omega

def T (n : Nat) := if n%2=0 then n/2 else (3*n+1)/2
private theorem T_even (n : Nat) : T (2*n)=n := by unfold T; split <;> omega
private theorem T_odd (n : Nat) : T (2*n+1)=3*n+2 := by unfold T; split <;> omega

/-- A finite backward path from y to m, every node strictly above the descent threshold of m. -/
inductive Above (m : Nat) : Nat → Prop where
  | stop (h : 4*m+2 < 5308443*m) : Above m m
  | step {u v} (edge : T v = u) (price : 4*m+2 < 5308443*u) (tail : Above m v) : Above m u

private def cost (m x : Ray) : Bool :=
  decide (4*m.1+2 < 5308443*x.1 ∧ 4*m.2 ≤ 5308443*x.2)
private theorem cost_sound {m x : Ray} (h : cost m x=true) (t : Nat) :
    4*val m t+2 < 5308443*val x t := by
  simp only [cost,decide_eq_true_eq] at h
  have k := Nat.mul_le_mul_right t h.2
  simp only [val,Nat.mul_add,←Nat.mul_assoc]
  omega

private def pair (odd : Bool) : Ray × Ray :=
  if odd then ((3,2),(2,1)) else ((1,0),(2,0))
private def walk (m x : Ray) : List Bool → Bool
  | [] => decide (x=m) && cost m x
  | b::bs =>
    let p := pair b
    let v := inverseRay p.1 x
    decide (mapRay p.1 v = x) && cost m x && walk m (mapRay p.2 v) bs

private theorem walk_sound (m x : Ray) (bs : List Bool) (h : walk m x bs=true) (t : Nat) :
    Above (val m t) (val x t) := by
  induction bs generalizing x with
  | nil =>
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨rfl,hc⟩ := h
    exact Above.stop (cost_sound hc t)
  | cons b bs ih =>
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨he,hc⟩,ht⟩ := h
    apply Above.step (v:=val (mapRay (pair b).2 (inverseRay (pair b).1 x)) t) _ (cost_sound hc t) (ih _ ht)
    apply Eq.trans _ (congrArg (fun z => val z t) he)
    rw [eval_map,eval_map]
    cases b with
    | false => simpa [pair] using T_even (val (inverseRay (pair false).1 x) t)
    | true => simpa [pair] using T_odd (val (inverseRay (pair true).1 x) t)

private def letters := "DDIIDDDIIIDDDIDIIDDIIDDIIDDIIIIDDDIDIDDDIDIIIIDIDIDIIDIIIDDIDIIDIDDDDDDIDDDIDDIIIIIIIIII".toList.map (· == 'I')
def source (t : Nat) := 9592+3^50*(2*t+1)
def endpoint (t : Nat) := 37602428693293425850563310591+75204857386586851700121796608*t
set_option maxRecDepth 4096
theorem legal_hit (t : Nat) :
    (source t)%2=1 ∧ (source t)%3^50=9592 ∧
    (endpoint t)%972=67 ∧ (endpoint t)%1024=1023 ∧
    4*endpoint t+2 < 5308443*source t ∧ Above (endpoint t) (T (source t)) := by
  have h := walk_sound (37602428693293425850563310591,75204857386586851700121796608)
    (1076846981537778883169762,2153693963075557766310747) letters (by decide +kernel) t
  have hs : source t = 717897987691852588779841+1435795975383705177540498*t := by
    unfold source; change 9592+717897987691852588770249*(2*t+1) = _; omega
  have ht : T (source t) = 1076846981537778883169762+2153693963075557766310747*t := by
    rw [hs]; unfold T; split <;> omega
  change (source t)%2=1 ∧ (source t)%717897987691852588770249=9592 ∧ _
  rw [ht,hs]; unfold endpoint; refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  exact h
#print axioms legal_hit
end CollatzConjecture.MixedCheckpointE10

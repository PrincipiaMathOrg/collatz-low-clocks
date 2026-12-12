import Collatz.Community.Ledger.Original54HeightOneBook
namespace CollatzConjecture.Remaining729Anchor
open Function
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

def N (q : ℕ) := 2^770+9*2^3439*q
def price := 2097152000*152*(24583*2308*3073*3641^2)*196609
private def run : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,n,m => (n,m)
  | t+1,n,m => if n%2=0 then run t (n/2) m else run t ((3*n+1)/2) (3*m)
private theorem correct (t n m : ℕ) :
    run t n m=(shortcutStep^[t] n,m*shortcutSlope t n) := by
  induction t generalizing n m with
  | zero=>simp [run,shortcutSlope]
  | succ t ih=>
    rw [run,Function.iterate_succ_apply,shortcutSlope]
    by_cases h : n%2=0
    · have even : Even n := Nat.even_iff.mpr h
      simp only [h,if_true,even,shortcutStep,one_mul]
      exact ih _ _
    · have odd : ¬Even n := fun e=>h (Nat.even_iff.mp e)
      simp only [h,if_false,odd,shortcutStep,ih,Prod.mk.injEq,true_and]
      ring


private theorem decode {t n endVal gain : ℕ} (h : run t n 1=(endVal,gain)) :
    shortcutStep^[t] n=endVal ∧ shortcutSlope t n=gain := by
  rw [correct,one_mul,Prod.mk.injEq] at h
  exact h
private theorem first {t n endVal : ℕ} (h : run t n 0=(endVal,0)) :
    shortcutStep^[t] n=endVal := by
  rw [correct,zero_mul,Prod.mk.injEq] at h
  exact h.1

theorem literal :
    shortcutStep^[4694] (72*2^770-854)=shortcutStep^[6122] (9*(72*2^770-854)-1) := by
  have a:=first (by decide +kernel : run 4694 (72*2^770-854) 0=(866,0))
  have b:=first (by decide +kernel : run 6122 (9*(72*2^770-854)-1) 0=(866,0))
  exact a.trans b.symm

private theorem cert4 : run 3435 (2^(770-4)-1) 1=(2335092088660752757090871018903291773213373318304531410669365885673023477073131238203396609979534188129602873753210264772850244052640615296160196304938821051519178898057500302297609576073391090890235988,3^2106) := by decide +kernel

theorem landing4 (q : ℕ) : ∃ x,0<x ∧ price*x≤81000*(N q-12) ∧
    shortcutStep^[3435] (N q/16-1)=x := by
  obtain ⟨val,slope⟩:=decode cert4
  have shifted : N q/16-1=(2^(770-4)-1)+2^3435*((9*2^0)*q) := by unfold N;omega
  refine ⟨2335092088660752757090871018903291773213373318304531410669365885673023477073131238203396609979534188129602873753210264772850244052640615296160196304938821051519178898057500302297609576073391090890235988+3^2106*((9*2^0)*q),by omega,?_,?_⟩
  · unfold price N;omega
  · rw [shifted,shortcutIterate_add_pow,val,slope]
private theorem cert3 : run 3274 (2^(770-3)-1) 1=(2943034333398403648114596739525491277209035254747649474296782117964342417137895726003742889002258542659161670234264228716939919889369319707725703185777058595097038004238851014311499645385442575971497366,3^2004) := by decide +kernel

theorem landing3 (q : ℕ) : ∃ x,0<x ∧ price*x≤81000*(N q-12) ∧
    shortcutStep^[3274] (N q/8-1)=x := by
  obtain ⟨val,slope⟩:=decode cert3
  have shifted : N q/8-1=(2^(770-3)-1)+2^3274*((9*2^162)*q) := by unfold N;omega
  refine ⟨2943034333398403648114596739525491277209035254747649474296782117964342417137895726003742889002258542659161670234264228716939919889369319707725703185777058595097038004238851014311499645385442575971497366+3^2004*((9*2^162)*q),by omega,?_,?_⟩
  · unfold price N;omega
  · rw [shifted,shortcutIterate_add_pow,val,slope]
def M (q : ℕ) := 2^770+9*2^3133*q
def C (q : ℕ) := 72*M q-854

private theorem liveCert0 : run 1446 (72*2^770-854) 1=(3376880293682345206343209088249941779546293244954254083849950908602439999178906363457843127738934078967650926115317421900247275694252516081562036923866103083609975220377105004564818602601489331847452931,3^845) := by decide +kernel

theorem live0 (q : ℕ) : ∃ x,0<x ∧ price*x≤81000*(M q-12) ∧
    shortcutStep^[1446] (C q)=x := by
  obtain ⟨val,slope⟩:=decode liveCert0
  have shifted : C q=(72*2^770-854)+2^1446*((9*9*2^1690)*q) := by unfold C M;omega
  refine ⟨3376880293682345206343209088249941779546293244954254083849950908602439999178906363457843127738934078967650926115317421900247275694252516081562036923866103083609975220377105004564818602601489331847452931+3^845*((9*9*2^1690)*q),by omega,?_,?_⟩
  · unfold price M;omega
  · rw [shifted,shortcutIterate_add_pow,val,slope]

private theorem liveCert1 : run 3136 (648*2^770-7687) 1=(2506573966448743019866689159297784262233983549049217664327446771195422476867506107274110851858169030176541413364775037520832880457447161616357422265095297065420707724427672474780116860160875280189975614,3^1909) := by decide +kernel

theorem live1 (q : ℕ) : ∃ x,0<x ∧ price*x≤81000*(M q-12) ∧
    shortcutStep^[3136] (9*C q-1)=x := by
  obtain ⟨val,slope⟩:=decode liveCert1
  have shifted : 9*C q-1=(648*2^770-7687)+2^3136*((9*81*2^0)*q) := by unfold C M;omega
  refine ⟨2506573966448743019866689159297784262233983549049217664327446771195422476867506107274110851858169030176541413364775037520832880457447161616357422265095297065420707724427672474780116860160875280189975614+3^1909*((9*81*2^0)*q),by omega,?_,?_⟩
  · unfold price M;omega
  · rw [shifted,shortcutIterate_add_pow,val,slope]
#print axioms literal
#print axioms live0
#print axioms live1
#print axioms landing4
#print axioms landing3
end CollatzConjecture.Remaining729Anchor

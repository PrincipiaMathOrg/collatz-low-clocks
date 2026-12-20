import Collatz.Community.Ledger.Lower16DutyContraction
namespace CollatzConjecture.Lower16PhysicalAdjacent
open Lower16DutyEndpoints (X b lower upper)
open Lower16DutyContraction (period steps1 steps2)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem at61 {t v : ℕ} (hit : X t=499+2048*v) :
    shortcutStep^[61] (b t)=533+2187*v ∧ shortcutStep^[61] (9*b t-1)=532+2187*v :=by
  constructor
  · rw [show 61=11+50 by decide,Function.iterate_add_apply,lower,hit,
      show 9*(499+2048*v)-7=4484+18432*v by omega]
    exact lift (i:=11) (j:=0) (b:=4484) (n:=533) (bs:=18432) (ns:=2187) (by decide +kernel) v
  · rw [show 61=11+50 by decide,Function.iterate_add_apply,upper,hit,
      show 2187*(499+2048*v)-1777=1089536+4478976*v by omega]
    exact lift (i:=11) (j:=0) (b:=1089536) (n:=532) (bs:=4478976) (ns:=2187) (by decide +kernel) v

theorem hit3 (n : ℕ) : shortcutStep^[3] (5+8*n)=shortcutStep^[3] (4+8*n) :=
  lift (i:=3) (j:=3) (b:=5) (n:=4) (bs:=8) (ns:=8) (by decide +kernel) n
theorem miss2 (n : ℕ) : shortcutStep^[2] (5+8*n)≠shortcutStep^[2] (4+8*n) :=by
  have lo : shortcutStep^[2] (5+8*n)=4+6*n :=
    lift (i:=2) (j:=0) (b:=5) (n:=4) (bs:=8) (ns:=6) (by decide +kernel) n
  have hi : shortcutStep^[2] (4+8*n)=1+2*n :=
    lift (i:=2) (j:=0) (b:=4) (n:=1) (bs:=8) (ns:=2) (by decide +kernel) n
  omega
def First (a b h : ℕ) : Prop:= shortcutStep^[h] a=shortcutStep^[h] b ∧
  ∀ i<h,shortcutStep^[i] a≠shortcutStep^[i] b
theorem first {a b h j w : ℕ} (l : shortcutStep^[h] a=2+4^j*w)
    (u : shortcutStep^[h] b=1+4^j*w) (digit : 3^j*w%8=3) : First a b (h+2*j+3) :=by
  let n:=3^j*w/8
  have shape : 3^j*w=3+8*n :=by dsimp [n];omega
  have eqs : shortcutStep^[h+2*j] a=5+8*n ∧ shortcutStep^[h+2*j] b=4+8*n :=by
    rw [Nat.add_comm h,Function.iterate_add_apply,Function.iterate_add_apply,l,u,period 2 steps2,
      period 1 steps1,shape]
    omega
  have H : shortcutStep^[h+2*j+3] a=shortcutStep^[h+2*j+3] b :=by
    rw [Nat.add_comm (h+2*j) 3,Function.iterate_add_apply (m:=3) (n:=h+2*j),Function.iterate_add_apply (m:=3) (n:=h+2*j),eqs.1,eqs.2]
    exact hit3 n
  refine ⟨H,?_⟩
  intro i early eq
  have late : shortcutStep^[h+2*j+2] a=shortcutStep^[h+2*j+2] b :=by
    let d:=h+2*j+2-i
    have sum : h+2*j+2=d+i :=by dsimp [d];omega
    rw [sum,Function.iterate_add_apply,Function.iterate_add_apply,eq]
  rw [Nat.add_comm (h+2*j) 2,Function.iterate_add_apply (m:=2) (n:=h+2*j),Function.iterate_add_apply (m:=2) (n:=h+2*j),eqs.1,eqs.2] at late
  exact miss2 n late

theorem coarse {t v j w : ℕ} (hit : X t=499+2048*v) (run : 531+2187*v=4^j*w)
    (digit : 3^j*w%8=3) : First (b t) (9*b t-1) (64+2*j) :=by
  obtain ⟨l,u⟩:=at61 hit
  rw [show 64+2*j=61+2*j+3 by omega]
  apply first (w:=w)
  · rw [l,←run];omega
  · rw [u,←run];omega
  · exact digit
#print axioms coarse
#print axioms first
end CollatzConjecture.Lower16PhysicalAdjacent

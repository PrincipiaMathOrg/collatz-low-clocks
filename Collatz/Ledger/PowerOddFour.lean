import Collatz.Ledger.PowerOddParents
import Collatz.Ledger.PowerOddFold

/-!
# Two independent fourth ancestors

The first removes two of the three odd classes at 2 modulo 9.
The second applies at multiples of 3. Three extra inverse steps
there cost nothing because their common cofactor is even.
-/
namespace CollatzConjecture.PowerOddFour
open PowerSixRedirect (Route route)
open PowerOddRoute (finish base)
open PowerOddNormal (normal)
open PowerOddParents (improve contact)
open PowerSixOrbit (head middle)
set_option maxRecDepth 126000
set_option maxHeartbeats 145000000

variable {R : Route} {H : ℕ → ℕ} {J : ℕ → ℕ → ℕ} {x y i j k m : ℕ}

def Large (x y : ℕ) :=
  3*x≤y ∧ (y%3=1 → 6*x+1≤y) ∧ (y%3=2 → 9*x+1≤2*y)

theorem lower (f : (improve R H J).Fixed x) (p : 0 < m) (e : m%2=0)
    (l : i≤H x) (a : j≤J x i) (k : ℕ)
    (w : shortcutStep^[j] (3^k*m-1)=shortcutStep^[i] (6*x+1)) :
    x≤R.dest (normal (2^k*m-1)) := by
  have z : 1≤3^k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have q:=Nat.mul_le_mul_right m z
  have t:=contact f (y:=3^k*m-1) (by omega) l a w
  rwa [PowerOddFold.through p e k] at t

theorem tower (f : (improve R H J).Fixed x) (g : 1<x) (p : 0 < m) (e : m%2=0)
    (l : i≤H x) (a : j≤J x i) (k : ℕ)
    (w : shortcutStep^[j] (3^k*m-1)=shortcutStep^[i] (6*x+1)) :
    Large x (2^k*m-1) := by
  have z : 1≤2^k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have q:=Nat.mul_le_mul_right m z
  have b : 0<2^k*m-1 := by omega
  have d:=(lower f p e l a k w).trans (R.down (PowerOddNormal.odd b))
  unfold Large
  by_contra! bad
  exact d.not_gt (PowerOddNormal.small g b (by omega))

theorem last (x : ℕ) : shortcutStep^[2] (8*x+1)=6*x+1 := by
  have a : shortcutStep (8*x+1)=12*x+2 := by
    simp only [shortcutStep,Nat.even_iff];split <;> omega
  have b : shortcutStep (12*x+2)=6*x+1 := by
    simp only [shortcutStep,Nat.even_iff];split <;> omega
  exact (congrArg shortcutStep a).trans b

theorem two (s : x%9=2) : shortcutStep^[4] ((32*x-1)/9)=6*x+1 := by
  have a : shortcutStep ((32*x-1)/9)=(16*x+1)/3 := by
    simp only [shortcutStep,Nat.even_iff];split <;> omega
  have b : shortcutStep ((16*x+1)/3)=8*x+1 := by
    simp only [shortcutStep,Nat.even_iff];split <;> omega
  rw [show 4=2+2 by decide,Function.iterate_add_apply]
  have h : shortcutStep^[2] ((32*x-1)/9)=8*x+1 := (congrArg shortcutStep a).trans b
  rw [h,last]

theorem zero (s : x%3=0) : shortcutStep^[4] (32*(x/3)+1)=6*x+1 := by
  have a : shortcutStep (32*(x/3)+1)=16*x+2 := by
    simp only [shortcutStep,Nat.even_iff];split <;> omega
  have b : shortcutStep (16*x+2)=8*x+1 := by
    simp only [shortcutStep,Nat.even_iff];split <;> omega
  rw [show 4=2+2 by decide,Function.iterate_add_apply]
  have h : shortcutStep^[2] (32*(x/3)+1)=8*x+1 := (congrArg shortcutStep a).trans b
  rw [h,last]

theorem first (f : (improve R H J).Fixed x) (a : 4≤J x 0) (s : x%9=2) :
    x%54=11 := by
  have o:=f.1
  have q:=PowerOddParents.floor f (by omega) (by omega) (Nat.zero_le _) a
    (show shortcutStep^[4] ((32*x-1)/9)=shortcutStep^[0] (6*x+1) from two s)
  omega

theorem second (f : (improve R H J).Fixed x) (a : 4≤J x 0) (s : x%81=15) :
    x%243=96 := by
  let m:=6+32*(x/81)
  have e : 3^3*m-1=32*(x/3)+1 := by unfold m;norm_num;omega
  have w : shortcutStep^[4] (3^3*m-1)=shortcutStep^[0] (6*x+1) := by
    rw [e]; exact zero (by omega)
  have t:=tower f (by omega) (by unfold m;omega) (by unfold m;omega)
    (Nat.zero_le _) a 3 w
  unfold Large m at t
  norm_num at t
  omega

def Pass (x : ℕ) := (x%9=2 → x%54=11) ∧ (x%81=15 → x%243=96)

theorem pass (f : (improve R H J).Fixed x) (a : 4≤J x 0) : Pass x :=
  ⟨first f a,second f a⟩

theorem old (k : ℕ) : (finish (fun _ => 0)).Fixed (47+13824*k) := by
  let y:=47+13824*k
  have o : y%2=1 := by unfold y;omega
  have p : route.Fixed y:=⟨o,(PowerSixRedirect.fixed_iff o).mpr (by
    unfold PowerSixRedirect.Clear y;omega)⟩
  have l : PowerOddExit.Clear y := by unfold PowerOddExit.Clear y;omega
  have g : PowerOddExit.exit y=y := by
    unfold PowerOddExit.Clear at l
    unfold PowerOddExit.exit
    split_ifs <;> omega
  have a : base.Fixed y := by
    apply (PowerOddRoute.exits.exact_fixed route).mpr
    refine ⟨p,?_⟩
    change PowerOddExit.hop y=y
    rw [PowerOddExit.hop,ite_eq_left g]
  apply ((PowerOddRoute.inspect (fun _ => 0)).exact_fixed base).mpr
  exact ⟨a,rfl⟩

theorem removed (k : ℕ) (a : 4≤J (47+13824*k) 0) :
    ¬(improve R H J).Fixed (47+13824*k) := by
  intro f
  have q:=first f a (by omega)
  omega

theorem returning (s : x%54=11) :
    normal ((32*x-1)/9)=13+64*(x/54) ∧ x<normal ((32*x-1)/9) := by
  let y:=13+64*(x/54)
  have q : (32*x-1)/9=3*y := by unfold y;omega
  have h : head (middle y)%4=1 := by
    rw [head,dite_eq_left (by unfold middle y;omega),
      head,dite_eq_left (by unfold middle y;omega),head,dite_eq_right (by unfold middle y;omega)]
    unfold middle y
    omega
  have t : normal (3*y)=y := by
    rw [normal,ite_eq_right (by unfold y;omega),ite_eq_right (by unfold y;omega),
      ite_eq_right (by omega),ite_eq_right (by unfold y;omega),ite_eq_right (by omega),
      show 3*y/3=y by omega,ite_eq_left h]
  rw [q,t]
  exact ⟨rfl,by unfold y;omega⟩

#print axioms lower
#print axioms tower
#print axioms last
#print axioms two
#print axioms zero
#print axioms first
#print axioms second
#print axioms pass
#print axioms old
#print axioms removed
#print axioms returning
end CollatzConjecture.PowerOddFour

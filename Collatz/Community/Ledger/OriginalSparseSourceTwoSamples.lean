import Collatz.Community.Ledger.OriginalSparseSourceWordMinimum

/-!
# Two observed pairs determine the cheapest ordinary comparison

There is no assumed formula for either proposed child. The children are
positive integers congruent to one modulo nine. Their ordinary words are
the same at two different original inputs. The two inputs can be chosen
at any separation prime to three. Both target clocks are inside the
initial signed prefixes, in either order. The observed cost per unit
increase of the input decides whether a cheaper rule is possible.
-/
namespace CollatzConjecture.OriginalSparseSourceTwoSamples

open Function
open TriplingPhysicalBitHorizonWords (Route odds offset odds_le route_iff)
open OriginalGapTwoMeetingDescent (physical)
open OriginalSparseSourceWordMinimum (mass Matches)
open OriginalSparseSourceCenterMinimum (Address)
open OriginalPairSparseInheritance (Z)
open private stationary from Collatz.Community.Ledger.OriginalSparseSourceWordMinimum

/-- A pair of original forward-orbit comparisons at one input, with
arbitrary independent ordinary words on the two candidate arms. -/
structure Sample (u c i h : ℕ) (rev : Bool) (l k : List Bool) : Prop where
  phase : c%9=1
  deep : 2^(max i h+3)∣physical u+3
  lower : Route l c (shortcutStep^[i+3] (if rev then physical u+2 else physical u))
  upper : Route k (9*c-1) (shortcutStep^[h+3] (if rev then physical u else physical u+2))

private def target (rev : Bool) (i : ℕ) := i+1+(if rev then 2 else 0)

private theorem line {u c i h : ℕ} {rev : Bool} {l k : List Bool} (a : Sample u c i h rev l k) :
    (2^(i+1)*3^(odds l))*c + 2^(i+1)*(2^l.length+offset l) =
      (2^l.length*3^(target rev i))*mass u := by
  have q:=stationary ((pow_dvd_pow 2 (Nat.add_le_add_right (Nat.le_max_left i h) 3)).trans a.deep)
  let y:=shortcutStep^[i+3] (if rev then physical u+2 else physical u)
  have en : 2^(i+3)*(y+1)=4*3^(target rev i)*mass u := by
    cases rev
    · simpa only [y,target,Bool.false_eq_true,ite_false,Nat.add_zero,Nat.add_comm 1 i] using q.1
    · simpa only [y,target,ite_true,show i+1+2=3+i by omega] using q.2
  have w : 2^l.length*y=3^(odds l)*c+offset l := (route_iff ..).mp a.lower
  have p : 2^(i+3)=4*2^(i+1) := by rw [show i+3=(i+1)+2 by omega,pow_add];ring
  rw [p] at en
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<4)
  calc _ = (4*2^(i+1))*((3^(odds l)*c+offset l)+2^l.length) := by ring
       _ = 2^l.length*((4*2^(i+1))*(y+1)) := by rw [←w];ring
       _ = _ := by rw [en];ring

private theorem differences {A K D a b x y : ℕ} (pk : 0<K) (xy : x<y)
    (one : A*a+D=K*x) (two : A*b+D=K*y) : a<b ∧ A*(b-a)=K*(y-x) := by
  have grow:=Nat.mul_lt_mul_of_pos_left xy pk
  have ab : a<b := by
    by_contra! bad
    have := Nat.mul_le_mul_left A bad
    omega
  exact ⟨ab,by rw [Nat.mul_sub,Nat.mul_sub];omega⟩

private theorem two_three {m : ℕ} (mpos : 0 < m) : 3*2^m ≤ 2*3^m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  simp only [pow_succ]
  have := Nat.pow_le_pow_left (by decide : 2≤3) k
  omega

private theorem exponents {L o i d x y : ℕ} (od : o≤L) (yp : 0<y)
    (small : 729*x≤1024*y) (raw : 2^(i+1)*3^o*x=2^L*3^(i+1+d)*y) :
    ∃ s j : ℕ, o=i+1+d+s ∧ L=i+1+j ∧ 3^s*x=2^j*y := by
  let t:=i+1+d
  have main : 2^t*3^o*x=2^L*2^d*3^t*y := calc
    _ = 2^d*(2^(i+1)*3^o*x) := by dsimp only [t];rw [pow_add];ring
    _ = _ := by rw [raw];dsimp only [t];ring
  have above : t≤o := by
    by_contra! bad
    let g:=t-o
    let e:=L-o
    have tg : t=o+g := by dsimp only [g];omega
    have le : L=o+e := by dsimp only [e];omega
    rw [tg,le,pow_add (2:ℕ) o g,pow_add (3:ℕ) o g,pow_add (2:ℕ) o e] at main
    have cheap : 2^g*x=2^e*2^d*(3^g*y) := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^o*3^o)
      nlinarith only [main]
    have base : 3^g*y≤2^g*x := by
      rw [cheap]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    have ratio := Nat.mul_le_mul_right y (two_three (show 0<g by dsimp only [g];omega))
    have scaled : 2^g*(3*y)≤2^g*(2*x) := calc
      _ = (3*2^g)*y := by ring
      _ ≤ (2*3^g)*y := ratio
      _ = 2*(3^g*y) := by ring
      _ ≤ 2*(2^g*x) := Nat.mul_le_mul_left 2 base
      _ = _ := by ring
    have := Nat.le_of_mul_le_mul_left scaled (by positivity : 0<2^g)
    omega
  let s:=o-t
  let j:=L-(i+1)
  have os : o=t+s := by dsimp only [s];omega
  have jl : L=i+1+j := by dsimp only [j,t] at *;omega
  refine ⟨s,j,os,jl,?_⟩
  change 2^(i+1)*3^o*x=2^L*3^t*y at raw
  rw [os,jl,pow_add (3:ℕ) t s,pow_add (2:ℕ) (i+1) j] at raw
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^(i+1)*3^t)
  nlinarith only [raw]

private theorem intercept {L o i t k c m s j : ℕ} (os : o=t+s) (jl : L=i+1+j)
    (raw : (2^(i+1)*3^o)*c + 2^(i+1)*k = (2^L*3^t)*m) :
    3^t*(3^s*c)+k=3^t*(2^j*m) := by
  rw [os,jl,pow_add (3:ℕ) t s,pow_add (2:ℕ) (i+1) j] at raw
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^(i+1))
  nlinarith only [raw]

private theorem progression {s j p u v a b : ℕ} (gap : Nat.Coprime 3 (v-u)) (uv : u<v)
    (aa : a%9=1) (bb : b%9=1) (ab : a<b)
    (base : 3^s*a+p=2^j*mass u) (diff : 3^s*(b-a)=2^j*(mass v-mass u)) :
    Address s j p u 0 := by
  have dm : mass v-mass u=188286357654*(v-u) := by dsimp only [mass];omega
  have nine : 9∣b-a := ⟨b/9-a/9,by omega⟩
  obtain ⟨n,eq⟩ := nine
  have div : 3^(s+2) ∣ (2^j*188286357654)*(v-u) := by
    refine ⟨n,?_⟩
    rw [dm,eq] at diff
    rw [pow_add (3:ℕ) s 2]
    calc _ = 2^j*(188286357654*(v-u)) := by ring
         _ = 3^s*(9*n) := diff.symm
         _ = _ := by ring
  obtain ⟨v',step⟩ := (gap.pow_left (s+2)).dvd_of_dvd_mul_right div
  rw [pow_add (3:ℕ) s 2] at step
  intro n
  refine ⟨a+9*(v'*n),by omega,?_⟩
  simp only [pow_zero,Nat.one_mul]
  have grow : mass (u+n)=mass u+188286357654*n := by dsimp only [mass];ring
  change 3^s*(a+9*(v'*n))+p=2^j*mass (u+n)
  rw [grow,Nat.mul_add]
  calc _ = (3^s*a+p)+(3^s*3^2*v')*n := by ring
       _ = _ := by rw [base,←step];ring

/-- Two literal matches in distinct ternary classes, with no greater
observed rate of growth than Z, force the two children to be Z itself.
There is no assumed form, integrality law or uniform domain for the child. -/
theorem observed {u v a b i h : ℕ} {rev : Bool} {l k : List Bool}
    (uv : u<v) (gap : Nat.Coprime 3 (v-u))
    (one : Sample u a i h rev l k) (two : Sample v b i h rev l k)
    (cost : b-a≤264479053824*(v-u)) :
    a=Z u ∧ b=Z v ∧ rev=true := by
  have grow : mass u < mass v := by dsimp only [mass];omega
  have lo:=line one
  have hi:=line two
  obtain ⟨ab,delta⟩ := differences (by positivity) grow lo hi
  have cost' : 729*(b-a)≤1024*(mass v-mass u) := by dsimp only [mass];omega
  obtain ⟨s,j,os,jl,diff⟩ := exponents (odds_le l) (by omega : 0 < mass v-mass u) cost' delta
  have first:=intercept os jl lo
  change 3^(target rev i)*(3^s*a)+(2^l.length+offset l)=3^(target rev i)*(2^j*mass u) at first
  have le : 3^s*a≤2^j*mass u := Nat.le_of_mul_le_mul_left
    ((Nat.le_add_right _ _).trans_eq first) (by positivity)
  let p:=2^j*mass u-3^s*a
  have base : 3^s*a+p=2^j*mass u := by dsimp only [p];omega
  have base' : 3^s*b+p=2^j*mass v := by
    rw [Nat.mul_sub,Nat.mul_sub] at diff
    have ag:=Nat.mul_le_mul_left (3^s) (Nat.le_of_lt ab)
    have mg:=Nat.mul_le_mul_left (2^j) (Nat.le_of_lt grow)
    omega
  have addr:=progression gap uv one.phase two.phase ab base diff
  have slim : 729*2^j ≤ 1024*3^s := by
    apply Nat.le_of_mul_le_mul_right (c:=mass v-mass u) _ (by omega)
    calc (729*2^j)*(mass v-mass u) = 3^s*(729*(b-a)) := by rw [Nat.mul_assoc,←diff];ring
         _ ≤ 3^s*(1024*(mass v-mass u)) := Nat.mul_le_mul_left _ cost'
         _ = _ := by ring
  have hypot (q x : ℕ) (h0 : Sample q x i h rev l k) (eq : 3^s*x+p=2^j*mass q) :
      Matches s j p q i h rev l k :=
    ⟨h0.deep,x,by have := h0.phase;omega,eq,h0.lower,h0.upper⟩
  obtain ⟨_,_,_,order,which⟩ := OriginalSparseSourceWordMinimum.minimum_of_two_inputs
    addr slim uv (hypot u a one base) (hypot v b two base')
  exact ⟨which u a base,which v b base',order⟩

private theorem bounded_slope {A K D m0 m1 z0 z1 : ℕ}
    (many : ∀ N, ∃ u>N, ∃ c<z0+z1*u, A*c+D=K*(m0+m1*u)) :
    K*m1≤A*z1 := by
  by_contra! steep
  obtain ⟨u,large,c,small,eq⟩ := many (A*z0+D)
  have low := Nat.mul_le_mul_right u (show A*z1+1≤K*m1 by omega)
  have high := Nat.mul_le_mul_left A small.le
  rw [Nat.add_mul,Nat.one_mul] at low
  rw [Nat.mul_add,←Nat.mul_assoc] at high eq
  omega

/-- A fixed ordinary comparison that beats Z at arbitrarily large inputs
must read a ternary digit: every admitted input it matches, including
matches that cost more, lies in one residue class modulo three. -/
theorem one_ternary_digit {i h : ℕ} {rev : Bool} {l k : List Bool}
    (many : ∀ N, ∃ u>N, ∃ c<Z u, Sample u c i h rev l k) :
    ∃ r<3, ∀ u c, Sample u c i h rev l k → u%3=r := by
  let A:=2^(i+1)*3^(odds l)
  let K:=2^l.length*3^(target rev i)
  let D:=2^(i+1)*(2^l.length+offset l)
  have slope : K*188286357654 ≤ A*264479053824 := by
    apply bounded_slope (D:=D) (m0:=165564077216) (z0:=232561886239)
    intro N
    obtain ⟨u,size,c,lt,s⟩ := many N
    rw [(OriginalPairSparseInheritance.coordinates u).2.2.2] at lt
    exact ⟨u,size,c,lt,line s⟩
  have consistent {u v a b : ℕ} (uv : u<v) (phase : u%3≠v%3)
      (one : Sample u a i h rev l k) (two : Sample v b i h rev l k) : a=Z u ∧ b=Z v := by
    have inc : mass u < mass v := by dsimp only [mass];omega
    have gap : Nat.Coprime 3 (v-u) := Nat.prime_three.coprime_iff_not_dvd.mpr (by
      rintro ⟨q,hq⟩;omega)
    have pair:= (differences (by positivity) inc (line one) (line two)).2
    change A*(b-a)=K*(mass v-mass u) at pair
    have d : mass v-mass u=188286357654*(v-u) := by dsimp only [mass];omega
    rw [d,←Nat.mul_assoc] at pair
    have less := Nat.mul_le_mul_right (v-u) slope
    rw [←pair,Nat.mul_assoc A 264479053824 (v-u)] at less
    have pA : 0<A := by dsimp only [A];positivity
    have f:=observed uv gap one two (Nat.le_of_mul_le_mul_left less pA)
    exact ⟨f.1,f.2.1⟩
  obtain ⟨v,_,b,cheap,seed⟩ := many 0
  refine ⟨v%3,Nat.mod_lt _ (by decide),?_⟩
  intro u c s
  by_contra different
  rcases lt_trichotomy u v with before|same|after
  · exact (Nat.ne_of_lt cheap) (consistent before different s seed).2
  · exact different (same ▸ rfl)
  · exact (Nat.ne_of_lt cheap) (consistent after (Ne.symm different) seed s).1

#print axioms observed
#print axioms one_ternary_digit
end CollatzConjecture.OriginalSparseSourceTwoSamples

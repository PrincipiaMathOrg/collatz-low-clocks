import Collatz.Community.Ledger.PureDirectGradeResidues

namespace CollatzConjecture.DirectCofinalPackets
open Function DirectSimultaneousPackets DirectPrefixPackets

set_option maxRecDepth 2000

private theorem lift_atom {h o r x : ℕ} (a : Atom h o r x) (z : ℕ) :
    shortcutStep^[h] (r+2^h*z)=x+3^o*z ∧
    shortcutStep^[h] (9*(r+2^h*z)-1)=9*(x+3^o*z)-1 := by
  constructor
  · rw [shortcutIterate_add_two_pow_mul,a.lo,a.clo]
  · have he : 9*(r+2^h*z)=9*r+2^h*(9*z) := by ring
    have he' : 9*(r+2^h*z)-1=(9*r-1)+2^h*(9*z) := by
      rw [he]
      have := a.rpos
      omega
    rw [he',shortcutIterate_add_two_pow_mul,a.hi,a.chi]
    have he2 : 9*(x+3^o*z)=9*x+3^o*(9*z) := by ring
    rw [he2]
    have := a.xpos
    omega

private theorem select {h O b r : ℕ} (hr : r<2^h) :
    ∃ v z : ℕ, b+9*3^O*v=r+2^h*z := by
  let e (i : Fin (2^h)) : Fin (2^h) :=
    ⟨(9*3^O*(i:ℕ)+b)%2^h,Nat.mod_lt _ (by positivity)⟩
  have hi : Function.Injective e := by
    intro x y hxy
    have hmod : Nat.ModEq (2^h) (9*3^O*(x:ℕ)+b) (9*3^O*(y:ℕ)+b) :=
      congrArg Fin.val hxy
    have hc : Nat.Coprime (2^h) (9*3^O) := by
      rw [show 9*3^O=3^(O+2) by rw [pow_add];ring]
      exact ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
    have heq := (Nat.ModEq.add_right_cancel' b hmod).cancel_left_of_coprime hc
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using heq)
  obtain ⟨i,he⟩ := ((Finite.injective_iff_bijective).1 hi).2 (⟨r,hr⟩ : Fin (2^h))
  have hm : (9*3^O*(i:ℕ)+b)%2^h=r := congrArg Fin.val he
  have hd := Nat.mod_add_div (9*3^O*(i:ℕ)+b) (2^h)
  rw [hm] at hd
  exact ⟨i,(9*3^O*(i:ℕ)+b)/2^h,by omega⟩


/-- Strict aggregate slope suffices for a certified shrink on a cofinal
tail of a paired affine cylinder. No bound on the initial offset is needed. -/
theorem cofinal_of_affine {H O d c b : ℕ}
    (contacts : ∀ v, shortcutStep^[H] (input H c v)=output O b v ∧
      shortcutStep^[H] (9*input H c v-1)=9*output O b v-1)
    (donor : ∀ v, 0 < input H c v ∧ input H c v%9=1 ∧
      EvenCoverActualParent.W (input H c v)=81000*input H c v)
    (slope : (2:ℕ)^(d+H)<3^O) :
    ∃ w, Packet H O d (input H c w) (output O b w) := by
  let w := 2^d*c+1
  have iEq (v : ℕ) : input H (input H c w) v=input H c (w+v) := by
    unfold input
    ring
  have oEq (v : ℕ) : output O (output O b w) v=output O b (w+v) := by
    unfold output
    ring
  refine ⟨w,⟨?_,?_,?_⟩⟩
  · intro v
    rw [iEq,oEq]
    exact contacts _
  · intro v
    rw [iEq]
    exact donor _
  · intro v
    rw [iEq,oEq]
    have hs : (2:ℕ)^d*2^H+1≤3^O := by rw [pow_add] at slope;omega
    have hm := Nat.mul_le_mul_right (9*(w+v)) hs
    have ha : 2^d*c<9*(w+v) := by dsimp only [w];omega
    have h1 : (2^d*2^H+1)*(9*(w+v))=
        2^d*(9*2^H*(w+v))+9*(w+v) := by ring
    have h2 : 3^O*(9*(w+v))=9*3^O*(w+v) := by ring
    rw [h1,h2] at hm
    unfold input output
    rw [Nat.mul_add]
    omega

/-- Append a paired atom, keeping the exact donor fee, and certify
any shrink allowed by the combined strict affine slope. -/
theorem extend_cofinal {H O delta d c b h o r x : ℕ}
    (p : Packet H O delta c b) (a : Atom h o r x)
    (slope : (2:ℕ)^(d+(H+h))<3^(O+o)) :
    ∃ c' b' z', Packet (H+h) (O+o) d c' b' ∧ b'=x+3^o*z' := by
  obtain ⟨v,z,hz⟩ := select (O:=O) (b:=b) a.rlt
  let c' := input H c v
  let b' := x+3^o*z
  have iEq (n : ℕ) : input (H+h) c' n=input H c (v+2^h*n) := by
    dsimp only [input,c'];rw [pow_add];ring
  have mEq (n : ℕ) : output O b (v+2^h*n)=r+2^h*(z+9*3^O*n) := by
    calc
      _ = (b+9*3^O*v)+2^h*(9*3^O*n) := by unfold output;ring
      _ = _ := by rw [hz];ring
  have oEq (n : ℕ) : output (O+o) b' n=x+3^o*(z+9*3^O*n) := by
    dsimp only [output,b'];rw [pow_add];ring
  have contacts (n : ℕ) :
      shortcutStep^[H+h] (input (H+h) c' n)=output (O+o) b' n ∧
      shortcutStep^[H+h] (9*input (H+h) c' n-1)=9*output (O+o) b' n-1 := by
    have h1 := p.contacts (v+2^h*n)
    have h2 := lift_atom a (z+9*3^O*n)
    constructor
    · rw [iEq,show H+h=h+H by omega,iterate_add_apply,h1.1,mEq,oEq]
      exact h2.1
    · rw [iEq,show H+h=h+H by omega,iterate_add_apply,h1.2,mEq,oEq]
      exact h2.2
  have donor (n : ℕ) : 0 < input (H+h) c' n ∧ input (H+h) c' n%9=1 ∧
      EvenCoverActualParent.W (input (H+h) c' n)=81000*input (H+h) c' n := by
    rw [iEq]
    exact p.donor _
  obtain ⟨w,p'⟩ := cofinal_of_affine contacts donor slope
  exact ⟨_,_,z+9*3^O*w,p',oEq w⟩

/-- The same nine published atoms with exact sufficient extra root
counts for a cofinal factor-eight shrink. -/
theorem nine_optimized_atoms (s : ℕ) (hs : s<9) :
    ∃ h o r x n, 4≤o ∧ Atom h o r x ∧
      (x+12)%81=(2:ℕ)^(812+66*s)%81 ∧
      58+29*n+h≤252 ∧ 39+19*n+o≤161 ∧
      (2:ℕ)^(3+(58+29*n+h))<3^(39+19*n+o) := by
  interval_cases s
  · exact ⟨12,4,3682,73,5,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide,by decide,by decide⟩
  · exact ⟨15,7,18351,1225,3,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide,by decide,by decide⟩
  · exact ⟨12,4,1410,28,5,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide,by decide,by decide⟩
  · exact ⟨10,4,579,46,3,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide,by decide,by decide⟩
  · exact ⟨11,4,1613,64,4,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide,by decide,by decide⟩
  · exact ⟨12,6,2735,487,2,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide,by decide,by decide⟩
  · exact ⟨20,8,132460,829,6,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide,by decide,by decide⟩
  · exact ⟨13,5,3971,118,4,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide,by decide,by decide⟩
  · exact ⟨17,7,105234,1756,5,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel,by decide,by decide,by decide⟩

/-- Every further root maintains the strict slope even when the
required shrink doubles at each step. -/
theorem extra_roots_slope {n h o : ℕ}
    (base : (2:ℕ)^(3+(58+29*n+h))<3^(39+19*n+o)) (j : ℕ) :
    (2:ℕ)^((3+j)+(58+29*(j+n)+h))<3^(39+19*(j+n)+o) := by
  induction j with
  | zero => simpa only [Nat.zero_add,Nat.add_zero] using base
  | succ j ih =>
    rw [show 3+(j+1)+(58+29*(j+1+n)+h)=
      3+j+(58+29*(j+n)+h)+30 by omega,
      show 39+19*(j+1+n)+o=39+19*(j+n)+o+19 by omega,pow_add (2:ℕ) _ 30,pow_add (3:ℕ) _ 19]
    calc
      _ < 3^(39+19*(j+n)+o)*(2:ℕ)^30 :=
        Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ _ := Nat.mul_le_mul_left _ (by decide : (2:ℕ)^30≤3^19)

/-- Improved clock and ternary-slope bounds using only the nine
already certified prefix atoms. -/
theorem optimized_packets (j s : ℕ) (hs : s<9) :
    ∃ H O c b, H≤252+29*j ∧ O≤161+19*j ∧ 2≤O ∧
      Packet H O (3+j) c b ∧ (b+12)%81=(4+18*s)%81 := by
  obtain ⟨h,o,r,x,n,ho,a,hx,hH,hO,hsl⟩ := nine_optimized_atoms s hs
  obtain ⟨c,b,p,_⟩ := arbitrary (j+n)
  obtain ⟨c',b',z,p',hb⟩ := extend_cofinal p a (extra_roots_slope hsl j)
  have hh : 3^o=81*3^(o-4) := by
    calc
      _ = 3^(4+(o-4)) := by congr 1;omega
      _ = _ := by rw [pow_add];norm_num
  have hz : (3^o*z)%81=0 := Nat.mod_eq_zero_of_dvd ⟨3^(o-4)*z,by rw [hh];ring⟩
  refine ⟨_,_,c',b',by omega,by omega,by omega,p',?_⟩
  rw [hb,show x+3^o*z+12=x+12+3^o*z by omega,Nat.add_mod,hz,Nat.add_zero,Nat.mod_mod,hx]
  exact PureDirectGradeResidues.phase81 s

#print axioms cofinal_of_affine
#print axioms extend_cofinal
#print axioms optimized_packets
end CollatzConjecture.DirectCofinalPackets

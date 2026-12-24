import Collatz.Community.Ledger.PureDirectArbitraryShrink

namespace CollatzConjecture.DirectPrefixPackets
open Function DirectSimultaneousPackets

/-- Equal-clock, equal-odd-count atom; no search or parity assumptions
beyond the four scalar certificates. -/
structure Atom (h o r x : ℕ) : Prop where
  rpos : 0<r
  rlt : r<2^h
  xpos : 0<x
  lo : shortcutStep^[h] r=x
  hi : shortcutStep^[h] (9*r-1)=9*x-1
  clo : shortcutOddCount h r=o
  chi : shortcutOddCount h (9*r-1)=o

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

private theorem atom_bound {h o r x : ℕ} (a : Atom h o r x) (z : ℕ) :
    r+2^h*z≤2^h*(x+3^o*z) := by
  have h1 : r≤2^h*x := by
    have h := Nat.mul_le_mul_left (2^h) (show 1≤x by have := a.xpos;omega)
    have hr := a.rlt
    simp only [mul_one] at h
    omega
  have h3 : 1≤(3:ℕ)^o := by
    have hp : 0<(3:ℕ)^o := by positivity
    omega
  have h2 : 2^h*z≤2^h*(3^o*z) := by
    apply Nat.mul_le_mul_left
    simpa only [one_mul] using Nat.mul_le_mul_right z h3
  calc
    _ ≤ 2^h*x+2^h*(3^o*z) := Nat.add_le_add h1 h2
    _ = _ := by ring

/-- Any paired atom can be appended to a packet. At most h bits of
certified shrink are lost, with an exact inherited donor fee. -/
theorem extend {H O d c b h o r x : ℕ}
    (p : Packet H O (d+h) c b) (a : Atom h o r x) :
    ∃ c' b' z', Packet (H+h) (O+o) d c' b' ∧ b' = x+3^o*z' := by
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
  refine ⟨c',b',z,?_,rfl⟩
  · constructor
    · intro n
      have h1 := p.contacts (v+2^h*n)
      have h2 := lift_atom a (z+9*3^O*n)
      constructor
      · rw [iEq,show H+h=h+H by omega,iterate_add_apply,h1.1,mEq,oEq]
        exact h2.1
      · rw [iEq,show H+h=h+H by omega,iterate_add_apply,h1.2,mEq,oEq]
        exact h2.2
    · intro n
      rw [iEq]
      exact p.donor _
    · intro n
      rw [iEq,oEq]
      have h1 := p.shrink (v+2^h*n)
      have h2 := atom_bound a (z+9*3^O*n)
      rw [mEq,pow_add] at h1
      by_contra hnot
      have h3 := Nat.mul_le_mul_left (2^h) (Nat.le_of_not_gt hnot)
      have h4 : 2^h*(2^d*input H c (v+2^h*n)) =
          2^d*2^h*input H c (v+2^h*n) := by ring
      rw [h4] at h3
      omega
/-- The nine frozen prefix recipes, collapsed by exact affine
composition to one atom per requested phase mod81. -/
theorem nine_atoms (s : ℕ) (hs : s<9) :
    ∃ h o r x, h≤20 ∧ 4≤o ∧ Atom h o r x ∧
      (x+12)%81=(2:ℕ)^(812+66*s)%81 := by
  interval_cases s
  · exact ⟨12,4,3682,73,by decide,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨15,7,18351,1225,by decide,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨12,4,1410,28,by decide,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨10,4,579,46,by decide,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨11,4,1613,64,by decide,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨12,6,2735,487,by decide,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨20,8,132460,829,by decide,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨13,5,3971,118,by decide,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel⟩
  · exact ⟨17,7,105234,1756,by decide,by decide,⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,by decide +kernel⟩

#print axioms extend
#print axioms nine_atoms
end CollatzConjecture.DirectPrefixPackets

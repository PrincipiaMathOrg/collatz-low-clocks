import Collatz.Community.Ledger.PureDirectSimultaneous58

namespace CollatzConjecture.DirectSimultaneousPackets
open Function

def input (H c v : ℕ) : ℕ := c+9*2^H*v
def output (O b v : ℕ) : ℕ := b+9*3^O*v

/-- A full paired dyadic-to-ternary affine cylinder with the original
bottom-row fee and an arbitrary certified strict shrink. -/
structure Packet (H O d c b : ℕ) : Prop where
  contacts : ∀ v, shortcutStep^[H] (input H c v)=output O b v ∧
    shortcutStep^[H] (9*input H c v-1)=9*output O b v-1
  donor : ∀ v, 0 < input H c v ∧ input H c v% 9=1 ∧
    EvenCoverActualParent.W (input H c v)=81000*input H c v
  shrink : ∀ v, 2^d*input H c v < output O b v

private theorem lift (h n a b d s : ℕ)
    (base : shortcutStep^[h] a=b)
    (slope : 3^shortcutOddCount h a*d=s) :
    shortcutStep^[h] (a+2^h*(d*n))=b+s*n := by
  rw [shortcutIterate_add_two_pow_mul,base,←mul_assoc,slope]

/-- The published root atom, valid on its entire dyadic cylinder. -/
theorem root (z : ℕ) :
    shortcutStep^[29] (893567+2^29*z)=1934470+3^19*z ∧
    shortcutStep^[29] (9*(893567+2^29*z)-1)=9*(1934470+3^19*z)-1 ∧
    2*(893567+2^29*z)<1934470+3^19*z := by
  have lo := lift 29 z 893567 1934470 1 (3^19)
    (by decide +kernel) (by decide +kernel)
  have hi := lift 29 z 8042102 17410229 9 (9*3^19)
    (by decide +kernel) (by decide +kernel)
  constructor
  · simpa only [one_mul] using lo
  constructor
  · rw [show 9*(893567+2^29*z)-1=8042102+2^29*(9*z) by omega,hi]
    omega
  · omega

/-- The published terminal atom restricted to its exact-fee row303
progression. No census is used. -/
theorem terminal : Packet 29 20 2 2154627739 13993535933 := by
  constructor
  · intro v
    have lo := lift 29 v 2154627739 13993535933 9 (9*3^20)
      (by decide +kernel) (by decide +kernel)
    have hi := lift 29 v 19391649650 125941823396 81 (81*3^20)
      (by decide +kernel) (by decide +kernel)
    constructor
    · unfold input output
      rw [show 2154627739+9*2^29*v=2154627739+2^29*(9*v) by omega,lo]
    · unfold input output
      rw [show 9*(2154627739+9*2^29*v)-1=19391649650+2^29*(81*v) by omega,hi]
      omega
  · intro v
    have norm : MersenneFiveWords.normal (input 29 2154627739 v) := by
      unfold MersenneFiveWords.normal
      right
      have rem : input 29 2154627739 v% 1152=667 := by unfold input;omega
      have rem32 : input 29 2154627739 v% 32=27 := by unfold input;omega
      refine ⟨by omega,?_,by omega⟩
      intro d
      obtain ⟨q,hq⟩ := (by decide : (32:ℕ) ∣ 2^23).trans d
      omega
    exact ⟨by unfold input;omega,by unfold input;omega,
      MersenneAdjacentPrice.exact_fee norm⟩
  · intro v
    unfold input output
    omega

/-- The odd slope of an arbitrary packet admits the next specified
root residue, without enumerating any of its lifts. -/
private theorem select (O b : ℕ) :
    ∃ v z : ℕ, b+9*3^O*v=893567+2^29*z := by
  let e (i : Fin (2^29)) : Fin (2^29) :=
    ⟨(9*3^O*(i:ℕ)+b)%2^29,Nat.mod_lt _ (by decide)⟩
  have hi : Function.Injective e := by
    intro x y hxy
    have hmod : Nat.ModEq (2^29) (9*3^O*(x:ℕ)+b) (9*3^O*(y:ℕ)+b) :=
      congrArg Fin.val hxy
    have hc : Nat.Coprime (2^29) (9*3^O) := by
      rw [show 9*3^O=3^(O+2) by rw [pow_add];ring]
      exact ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
    have heq := (Nat.ModEq.add_right_cancel' b hmod).cancel_left_of_coprime hc
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using heq)
  obtain ⟨i,he⟩ := ((Finite.injective_iff_bijective).1 hi).2 (⟨893567,by decide⟩ : Fin (2^29))
  have hm : (9*3^O*(i:ℕ)+b)%2^29=893567 := congrArg Fin.val he
  have hd := Nat.mod_add_div (9*3^O*(i:ℕ)+b) (2^29)
  rw [hm] at hd
  exact ⟨i,(9*3^O*(i:ℕ)+b)/2^29,by omega⟩

/-- Refine a packet's input progression by one root. The fee remains
exact, and the strict shrink doubles. This is a symbolic composition. -/
theorem extend_root {H O d c b : ℕ} (p : Packet H O d c b) :
    ∃ c' b', Packet (H+29) (O+19) (d+1) c' b' ∧ b'% 9=1 := by
  obtain ⟨v,z,hz⟩ := select O b
  let c' := input H c v
  let b' := 1934470+3^19*z
  have iEq (n : ℕ) : input (H+29) c' n=input H c (v+2^29*n) := by
    dsimp only [input,c']
    rw [pow_add]
    ring
  have mEq (n : ℕ) : output O b (v+2^29*n)=893567+2^29*(z+9*3^O*n) := by
    calc
      _ = (b+9*3^O*v)+2^29*(9*3^O*n) := by unfold output;ring
      _ = _ := by rw [hz];ring
  have oEq (n : ℕ) : output (O+19) b' n=1934470+3^19*(z+9*3^O*n) := by
    dsimp only [output,b']
    rw [pow_add]
    ring
  refine ⟨c',b',?_,by unfold b';omega⟩
  constructor
  · intro n
    have h1 := p.contacts (v+2^29*n)
    have h2 := root (z+9*3^O*n)
    constructor
    · rw [iEq,show H+29=29+H by omega,iterate_add_apply,h1.1,mEq,oEq]
      exact h2.1
    · rw [iEq,show H+29=29+H by omega,iterate_add_apply,h1.2,mEq,oEq]
      exact h2.2.1
  · intro n
    rw [iEq]
    exact p.donor _
  · intro n
    rw [iEq,oEq,pow_succ]
    have h1 := p.shrink (v+2^29*n)
    have h2 := (root (z+9*3^O*n)).2.2
    rw [mEq] at h1
    calc
      _ = 2*(2^d*input H c (v+2^29*n)) := by ring
      _ < 2*(893567+2^29*(z+9*3^O*n)) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
      _ < _ := h2

/-- Arbitrarily deep common-clock exact-fee donor packets. After at
least one root, the target base has precisely the needed residue mod9. -/
theorem arbitrary (j : ℕ) :
    ∃ c b, Packet (58+29*j) (39+19*j) (3+j) c b ∧ b% 9=1 := by
  induction j with
  | zero =>
    simpa only [Nat.mul_zero,Nat.add_zero] using extend_root terminal
  | succ j ih =>
    obtain ⟨c,b,p,_⟩ := ih
    obtain ⟨c',b',p',hr⟩ := extend_root p
    refine ⟨c',b',?_,hr⟩
    rwa [show 58+29*(j+1)=58+29*j+29 by omega,
      show 39+19*(j+1)=39+19*j+19 by omega,
      show 3+(j+1)=3+j+1 by omega]

#print axioms root
#print axioms terminal
#print axioms extend_root
#print axioms arbitrary
end CollatzConjecture.DirectSimultaneousPackets

import Collatz.Community.Ledger.MixedParityEnergy
namespace CollatzConjecture.MixedParityMesh
open Finset MixedParityEnergy
set_option maxRecDepth 6000

def cut (n : ℕ) := 120*n
def arm (A c h e n : ℕ) : Finset ℕ := (range (2^e)).filter fun v =>
  c≤A*v ∧ (n:ℤ)<(score h (A*v-c)).natAbs

theorem arm_bound {A : ℕ} (odd : Odd A) (c n : ℕ) {h e : ℕ} (time : h≤e) :
    n^2*(arm A c h e n).card≤h*2^e := by
  let f:=fun v=> (A*v-c)%2^e
  have cop : Nat.Coprime (2^e) A := (Nat.coprime_two_left.mpr odd).pow_left _
  have inj : (arm A c h e n).card≤(rare h e n).card := by
    apply card_le_card_of_injOn f
    · intro v hv
      obtain ⟨_,_,big⟩:=mem_filter.mp hv
      apply mem_filter.mpr;refine ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩
      have eq : shortcutOddCount h (f v)=shortcutOddCount h (A*v-c) := by
        rw [←shortcutOddCount_mod_pow h (f v),←shortcutOddCount_mod_pow h (A*v-c)]
        dsimp [f];rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 time)]
      simpa only [score,eq] using big
    intro v hv w hw same
    obtain ⟨vsmall,vok,_⟩:=mem_filter.mp hv
    obtain ⟨wsmall,wok,_⟩:=mem_filter.mp hw
    have eq : A*v-c ≡ A*w-c [MOD 2^e] := same
    have add:=eq.add_right c
    rw [Nat.sub_add_cancel vok,Nat.sub_add_cancel wok] at add
    have vweq : v%2^e=w%2^e := Nat.ModEq.cancel_left_of_coprime cop add
    simpa [Nat.mod_eq_of_lt (mem_range.mp vsmall),Nat.mod_eq_of_lt (mem_range.mp wsmall)] using vweq
  exact (Nat.mul_le_mul_left _ inj).trans (chebyshev time n)

def mesh (A c n : ℕ) := (range 120).biUnion fun j=>arm A c ((j+1)*n) (cut n) n

theorem mesh_bound {A : ℕ} (odd : Odd A) (c n : ℕ) :
    n^2*(mesh A c n).card≤14400*n*2^(cut n) := by
  have inc:=Nat.mul_le_mul_left (n^2) (card_biUnion_le (s:=range 120)
    (t:=fun j=>arm A c ((j+1)*n) (cut n) n))
  change n^2*(mesh A c n).card≤_ at inc
  rw [mul_sum] at inc
  calc
    _ ≤ _ := inc
    _ ≤ ∑ _j ∈ range 120,(120*n*2^(cut n)) := by
      apply sum_le_sum;intro j hj
      have time : (j+1)*n≤cut n := Nat.mul_le_mul_right n (mem_range.mp hj)
      exact (arm_bound odd c n time).trans (Nat.mul_le_mul_right _ time)
    _ = _ := by simp;ring

def both (A c D z n : ℕ) := mesh A c n ∪ mesh D z n

theorem total {A D n : ℕ} (oa : Odd A) (od : Odd D) (c z : ℕ) (large : 2^22≤n) :
    128*(both A c D z n).card≤2^(cut n) := by
  have hw:=Nat.mul_le_mul_left (n^2) (card_union_le (mesh A c n) (mesh D z n))
  rw [Nat.mul_add] at hw
  have sum:=hw.trans (Nat.add_le_add (mesh_bound oa c n) (mesh_bound od z n))
  have rhs : 14400*n*2^(cut n)+14400*n*2^(cut n)=n*(28800*2^(cut n)) := by ring
  change n^2*(both A c D z n).card≤_ at sum
  rw [show n^2*(both A c D z n).card=n*(n*(both A c D z n).card) by ring,rhs] at sum
  have one:=Nat.le_of_mul_le_mul_left sum (by omega : 0 < n)
  have f:=Nat.mul_le_mul_right (both A c D z n).card (by omega : 128*28800≤n)
  have out : 28800*(128*(both A c D z n).card)≤28800*2^(cut n) := by
    rw [←Nat.mul_assoc,Nat.mul_comm 28800 128];exact f.trans one
  exact Nat.le_of_mul_le_mul_left out (by decide)

theorem control {A c n v : ℕ} (np : 0 < n) (small : v<2^(cut n)) (ok : c≤A*v)
    (clear : v∉mesh A c n) {h : ℕ} (bound : h≤cut n) :
    |score h (A*v-c)|≤2*n := by
  let j:=h/n
  let base:=j*n
  have jb : j≤120 := Nat.le_of_mul_le_mul_right
    ((Nat.div_mul_le_self h n).trans bound) np
  have rem:=Nat.mod_lt h np
  have part:=Nat.mod_add_div h n
  have identity : base+h%n=h := by dsimp [base,j];rw [Nat.mul_comm];omega
  have grid : |score base (A*v-c)|≤n := by
    by_cases zero : j=0
    · simp [base,zero,score,shortcutOddCount]
    have restore : j-1+1=j := Nat.sub_add_cancel (Nat.pos_of_ne_zero zero)
    have k : j-1∈range 120 := mem_range.mpr (by omega)
    by_contra! high
    have fault : v∈arm A c ((j-1+1)*n) (cut n) n := by
      apply mem_filter.mpr;refine ⟨mem_range.mpr small,ok,?_⟩
      rw [restore]
      simpa [base] using high
    exact clear ((mem_biUnion (b:=v) (s:=range 120) (t:=fun z=>arm A c ((z+1)*n) (cut n) n)).mpr ⟨j-1,k,fault⟩)
  have near:=distance base (h%n) (A*v-c)
  rw [identity] at near
  rw [abs_le] at grid near ⊢;omega

#print axioms arm_bound
#print axioms total
#print axioms control
end CollatzConjecture.MixedParityMesh

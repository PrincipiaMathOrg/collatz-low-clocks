import Collatz.Community.Ledger.FourArmBalanced
import Collatz.Community.Ledger.OriginalGate54BothGrades

namespace CollatzConjecture.FourArmFreeDigits
open Finset Function FourArmBalanced OriginalGate54Balanced
open FundedPopulationStrip MixedParityMesh MixedParityEnergy OriginalGate54BothGrades
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4000

def bits (m : ℕ) := 2*(9*m/2-8)
def gap (m : ℕ) := 513*2^(E m-12)

private theorem crude (k x : ℕ) : |score k x| ≤ k := by
  simpa [score,shortcutOddCount] using distance 0 k x

private theorem post {h x : ℕ} (ok : Good4 h x) (u k : ℕ) (hk : k ≤ h+12) :
    |score k (x+2^h*u)| ≤ 16 := by
  by_cases l : k≤h
  · rw [periodic _ _ _ _ l]
    exact (ok.1 _ l).trans (by decide)
  have e := distance h (k-h) (x+2^h*u)
  rw [Nat.add_sub_of_le (by omega),periodic h h x u (by omega)] at e
  have f := abs_le.mp ok.2
  rw [abs_le] at e ⊢
  omega

def start (s r A c : ℕ) := shortcutStep^[s] (A*(1+r)-c)
def rate (s r A c : ℕ) := shortcutSlope s (A*(1+r)-c)*A

private theorem odd_rate {A : ℕ} (oa : Odd A) (s r c : ℕ) : Odd (rate s r A c) := by
  unfold rate
  rw [shortcutSlope_eq_three_pow]
  exact (Odd.pow (by decide : Odd (3:ℕ))).mul oa

private theorem safe {s h m A c r t : ℕ} (ac : c≤A*(1+r)) (size : s+16≤9*m)
    (span : E m=s+h+12) (ok : Good4 h (start s r A c+rate s r A c*t)) (u : ℕ) :
    (1+r+2^s*t+2^(s+h)*u) ∉ mesh A c (9*m) := by
  let x := A*(1+r)-c
  let y := A*(1+r+2^s*t+2^(s+h)*u)-c
  have eq : shortcutStep^[s] y=start s r A c+rate s r A c*t+2^h*(rate s r A c*u) := by
    have rep : y=x+2^s*(A*t+2^h*(A*u)) := by
      have l := ac
      have e : A*(1+r+2^s*t+2^(s+h)*u) = A*(1+r)+2^s*(A*t+2^h*(A*u)) := by
        rw [pow_add];ring
      unfold y x
      rw [e];omega
    rw [rep,shortcutIterate_add_pow]
    unfold start rate x
    ring
  have control (k : ℕ) (hk : k≤E m) : |score k y| ≤ (↑(9*m) : ℤ) := by
    by_cases small : k≤ s
    · have := crude k y
      omega
    have e : score k y=score s y+score (k-s) (shortcutStep^[s] y) := by
      conv_lhs => rw [show k=s+(k-s) by omega]
      unfold score
      rw [shortcutOddCount_add]
      push_cast
      ring
    rw [e,eq]
    have a := abs_le.mp (crude s y)
    have b := abs_le.mp (post ok (rate s r A c*u) (k-s) (by omega))
    rw [abs_le]
    omega
  intro bad
  obtain ⟨j,hj,hit⟩:=mem_biUnion.mp bad
  have k:=Nat.mul_le_mul_right (9*m) (mem_range.mp hj)
  change (j+1)*(9*m) ≤ 120*(9*m) at k
  have when : (j+1)*(9*m) ≤ E m := by unfold E;omega
  have g:=abs_le.mp (control _ when)
  have lost:=(mem_filter.mp hit).2.2
  unfold y at g
  omega

private theorem phase {m : ℕ} (hm : 2≤ m) (z : ℕ) :
    ∃ u, 3072≤u ∧ u≤3098 ∧ (z+2^(E m-12)*u)%27=1 := by
  have e : E m-12=18*(60*m-1)+6 := by unfold E;omega
  have a : 2^(E m-12)%27=10 := by
    rw [e,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
  have lookup : ∀ r : Fin 27, ∃ j : Fin 27, (r.val+10*(3072+j.val))%27=1 := by decide +kernel
  obtain ⟨j,p⟩:=lookup ⟨z%27,by omega⟩
  refine ⟨3072+j.val,by omega,by have:=j.isLt;omega,?_⟩
  simpa [Nat.add_mod,Nat.mul_mod,a] using p

def kept (m C c D d : ℕ) (low : Bool) : Finset ℕ :=
  lane m low \ both C c D d (9*m)

theorem paired_from {m C c D d : ℕ} (hm : 2 ≤ m) (oc : Odd C) (od : Odd D)
    (r : ℕ) (hr : r<2^(bits m)) (lc : c≤C*(1+r)) (ld : d≤D*(1+r)) :
    ∃ v, 3072*2^(E m-12)+1+r ≤ v ∧ (v-1)%2^(bits m)=r ∧ v∈kept m C c D d true ∧
      v+gap m∈kept m C c D d false := by
  let s:=bits m
  let h:=E m-12-s
  let A:=3^(lower m)*K
  let B:=3^(upper m)*K
  have oa : Odd A := (Odd.pow (by decide : Odd (3:ℕ))).mul (by decide : Odd K)
  have ob : Odd B := (Odd.pow (by decide : Odd (3:ℕ))).mul (by decide : Odd K)
  have lb : 10 ≤ B := by
    have l:=Nat.mul_le_mul_right K (Nat.one_le_pow (upper m) 3 (by decide))
    dsimp [B];unfold K at *;omega
  have la : 1 ≤ A := by change 0 < 3^(lower m)*K; unfold K; positivity
  have span : E m = s+h+12 := by unfold h s bits E;omega
  have size : s+16 ≤ 9*m := by unfold s bits;omega
  have even : 2*(h/2)=h := by unfold h s bits E;omega
  obtain ⟨t,ht,ok⟩:=balanced_prefix4 (h/2) (start s r A 1) (start s r B 10)
    (start s r C c) (start s r D d) _ _ _ _ (odd_rate oa s r 1) (odd_rate ob s r 10)
    (odd_rate oc s r c) (odd_rate od s r d)
  rw [even] at ht ok
  obtain ⟨a1,a2,a3,a4,_⟩:=ok
  let z:=1+r+2^s*t
  let P:=2^(s+h)
  have ep : E m-12=s+h := by omega
  have pos : 0<P := Nat.two_pow_pos _
  have cap : 2^(cut (9*m))=4096*P := by
    rw [show cut (9*m)=12+(s+h) by unfold cut;unfold E at span;omega,pow_add]
    unfold P;norm_num
  have cap' : 2^(E m)=4096*P := by rwa [show E m=cut (9*m) by unfold cut E;omega]
  have bound : z ≤ P := by
    have l:=Nat.mul_le_mul_left (2^s) (show t+1≤2^h by omega)
    rw [Nat.mul_add,Nat.mul_one,←pow_add] at l
    change r<2^s at hr
    unfold z P;omega
  obtain ⟨u,lo,hi,ph⟩:=phase hm z
  rw [ep] at ph
  change (z+P*u)%27=1 at ph
  have avoid (j : ℕ) : z+P*j ∉ lost m ∧ z+P*j ∉ both C c D d (9*m) := by
    constructor
    · intro b
      rcases mem_union.mp b with left|right
      · exact safe (la.trans (Nat.le_mul_of_pos_right _ (show 0<1+r by omega))) size span a1 j left
      · exact safe (lb.trans (Nat.le_mul_of_pos_right _ (show 0<1+r by omega))) size span a2 j right
    · intro b
      rcases mem_union.mp b with left|right
      · exact safe lc size span a3 j left
      · exact safe ld size span a4 j right
  have bot:=Nat.mul_le_mul_left P lo
  have top:=Nat.mul_le_mul_left P hi
  have big : 0<z := by unfold z;omega
  have step : gap m=513*P := by unfold gap;rw [ep]
  refine ⟨z+P*u,?_,?_,?_,?_⟩
  · rw [ep];change 3072*P+1+r≤z+P*u; unfold z;omega
  · change (1+r+2^s*t+2^(s+h)*u-1)%2^s=r
    rw [show 1+r+2^s*t+2^(s+h)*u-1=r+2^s*(t+2^h*u) by rw [pow_add];ring_nf;omega,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  · exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(slice_mem).mpr
      ⟨by simp [ends,cap'];omega,by simp [ends,boundary,cap'];omega,ph⟩,
      (avoid u).1⟩,(avoid u).2⟩
  · have e : z+P*u+gap m=z+P*(u+513) := by rw [step];ring
    have ph' : (z+P*(u+513))%27=1 := by rw [Nat.mul_add];omega
    rw [e]
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(slice_mem).mpr
      ⟨by simp [ends,boundary,cap',Nat.mul_add];omega,
       by simp [ends,cap',Nat.mul_add];omega,ph'⟩,(avoid (u+513)).1⟩,(avoid (u+513)).2⟩
theorem paired {m C c D d : ℕ} (hm : 2 ≤ m) (oc : Odd C) (od : Odd D) (lc : c≤C) (ld : d≤D)
    (r : ℕ) (hr : r<2^(bits m)) :
    ∃ v, (v-1)%2^(bits m)=r ∧ v∈kept m C c D d true ∧
      v+gap m∈kept m C c D d false := by
  obtain ⟨v,_,p⟩:=paired_from hm oc od r hr
    (lc.trans (Nat.le_mul_of_pos_right _ (by omega))) (ld.trans (Nat.le_mul_of_pos_right _ (by omega)))
  exact ⟨v,p⟩
#print axioms paired_from
#print axioms paired

/-- Count paired choices by their distinct low residues, even with the extra two mesh exclusions. -/
theorem many {m C c D d : ℕ} (hm : 2 ≤ m) (oc : Odd C) (od : Odd D) (lc : c≤C) (ld : d≤D) :
    2^(bits m) ≤ ((kept m C c D d true).filter fun v => v+gap m∈kept m C c D d false).card := by
  let S:=(kept m C c D d true).filter fun v => v+gap m∈kept m C c D d false
  have cover : range (2^bits m) ⊆ S.image (fun v => (v-1)%2^bits m) := by
    intro r hr
    obtain ⟨v,eq,lo,hi⟩:=paired hm oc od lc ld r (mem_range.mp hr)
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨lo,hi⟩,eq⟩
  simpa only [card_range] using (card_le_card cover).trans card_image_le

#print axioms many
end CollatzConjecture.FourArmFreeDigits

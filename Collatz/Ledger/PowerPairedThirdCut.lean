import Collatz.Ledger.PowerPairedMultiple

/-!
# Crossings on the single-three arm, at the common strict prices

A first paired failure w has w+1=3H on this arm. Extract every
3 from 4H−1 and test the terminal residue. In the paired residue
only exponents 1 and 2 remain, with an explicit 3s that must
remain unpaid. The index and trit tests buy 3s in the very tree
where it is needed. The example families need no mask or paper.
-/
namespace CollatzConjecture.PowerPairedThird
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerPairedHeight (Early)
open PowerShortWitness (Missing)
open PowerAdjacentRules (Slot)
open PowerPairedLists (Cross Earlier)
set_option maxHeartbeats 6500000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {m w H D s k v d b a x z u c e f y : ℕ}
  {t : Slot → ℕ}

structure Phases (H : ℕ) : Prop where
  ten : H%1024≠0
  eight : H%512≠256
  four : ∀ h, H=16*h → h%2=1 → h%16=5 ∨ h%32=29 ∨ h%256=205
  six : ∀ v, H=64*v → v%2=1 → v%8=7
  seven : ∀ v, H=128*v → v%2=1 → v%8=5
  nine : ∀ v, H=512*v → v%2=1 → v%8=7

theorem phases (i : Inv P) (h : First P m) (l : Early P w) (g : Missing P w)
    (z : w+1=3*H) (n : ¬P (1+H)) : Phases H := by
  refine ⟨price81 i h l g z n,price8 i h l g z n,?_,?_,?_,?_⟩
  · intro v q o
    exact (odd_tail i h l g z q o n).2.imp_right (fun c => c.imp_right And.left)
  · exact fun _ q o => (six_tail i h l g z q o n).1
  · exact fun _ q o => (seven_tail i h l g z q o n).1
  exact fun _ q o => (nine_tail i h l g z q o n).1

def Leftover (k H m w s : ℕ) :=
  Small m w s ∧ m ≤ 3*s ∧
  ((k=1 ∧ H%8≠0 ∧ H=9*s+1) ∨ (k=2 ∧ Phases H ∧ Rate H s ∧ s%8=5))

theorem locate (i : Inv P) (h : First P m) (l : Early P w) (g : Missing P w)
    (q : w+1=3*H) (p : 0<k) (b : 4*H=3^k*D+1) (j : (2^k*D)%3=2) :
    ∃ s, Leftover k H m w s ∧ ¬P (3*s) := by
  have up:=deep i h l g q b j
  have o:=g.odd
  rcases (show k=1 ∨ k=2 by omega) with rfl|rfl
  · norm_num at b j
    obtain ⟨s,c,a,n,_⟩:=first i h l g q b j
    have y : m ≤ 3*s := le_of_not_gt fun r => n (h.earlier _ (by omega) r)
    exact ⟨s,⟨⟨by omega,a,by omega⟩,y,.inl ⟨rfl,one i h l g q b j,c⟩⟩,n⟩
  norm_num at b j
  obtain ⟨s,c,r⟩:=second i h l g q b j
  have d₀:=r.bits
  have y : m ≤ 3*s := le_of_not_gt fun a => r.gap (h.earlier _ (by omega) a)
  have y₀ : s < 3*w := by unfold Rate at c;omega
  exact ⟨s,⟨⟨by omega,r.small,y₀⟩,y,.inr
    ⟨rfl,phases i h l g q (two i l g q b j),c,d₀⟩⟩,r.gap⟩

theorem smaller (i : Inv P) (h : First P m) (l : Early P w) (g : Missing P w)
    (q : w+1=3*H) (p : 0<k) (b : 4*H=3^k*D+1) (j : (2^k*D)%3=2) :
    ∃ s, Leftover k H m w s ∧ ¬P (3*s) ∧ ¬Call (fun r => r<w) s := by
  obtain ⟨s,u,n⟩:=locate i h l g q p b j
  exact ⟨s,u,n,fun v => n (u.1.buy i h l l v)⟩

theorem tree (hi : 1 < m) (o : w%2=1) (q : w+1=3*H) (p : 0<k)
    (b₀ : 4*H=3^k*D+1) (j : (2^k*D)%3=2)
    (buy : ∀ s, Leftover k H m w s →
      Contract m w u c x z t s ∨ Tree d b a x z m t w u c e f (3*s)) :
    Cross d b a y x z m t w u c e f := by
  by_contra no
  have h:=minfail hi no
  have g : Missing (Tree d b a x z m t w u c e f) w :=
    ⟨o,.start (.inl rfl),fun n => no ⟨_,.inr (.inr ⟨w,.inl rfl,rfl⟩),n⟩,.last (.inl rfl)⟩
  obtain ⟨s,t₀,n⟩:=locate inv h early g q p b₀ j
  exact n ((buy s t₀).elim (purchase h t₀.1) id)

/-- Here every possible ordinary price and slot is left free. -/
theorem shifted (hi : 1 < m) (o : w%2=1) (q : w+7=81*v)
    (buy : ∀ s, Rate (27*v-2) s → s%8=5 → Small m w s → m ≤ 3*s →
      Contract m w u c x z t s ∨ Tree d b a x z m t w u c e f (3*s)) :
    Cross d b a y x z m t w u c e f := by
  apply tree hi o (H:=27*v-2) (by omega) (k:=2) (by decide) (D:=12*v-1)
    (by norm_num;omega) (by norm_num;omega)
  rintro s ⟨h,l,⟨t₀,_⟩|⟨_,_,r,p⟩⟩
  · omega
  exact buy s r p h l

theorem no_rate (hi : 1 < m) (o : w%2=1)
    (q : (w+7)%2187=0 ∨ (w+7)%2187=729 ∨ (w+7)%729=486) :
    Cross d b a y x z m t w u c e f := by
  apply shifted hi o (v:=(w+7)/81) (by omega)
  intro s r
  unfold Rate at r
  omega

/-- When the maximal earlier terminal is a multiple of three, any
    licence paying that one index is sufficient. -/
theorem wide (hi : 1 < m) (o : w%2=1) (q : w+7=81*v) (p : 3*s+1=8*v)
    (buy : Contract m w u c x z t s) :
    Cross d b a y x z m t w u c e f := by
  apply shifted hi o q
  intro l r _ _ _
  unfold Rate at r
  rw [show l=s by omega]
  exact .inl buy

/-- A family with a genuine earlier call of height nine. -/
theorem height_nine (hi : 1 < m) (o : w%2=1)
    (q : 8*(w+7)=81*(3*(3^9*v)+1)) (r : v%9=4) :
    Cross d b a y x z m t w u c e f := by
  norm_num at q
  apply wide hi o (v:=(w+7)/81) (by omega) (s:=19683*v) (by omega)
  left
  refine ⟨true,9,v,(4194304*v-1)/9,by omega,by norm_num,?_,.inl (by omega)⟩
  unfold PowerPairedHeight.Index PowerPairedHeight.factor
  norm_num
  omega

#print axioms phases
#print axioms locate
#print axioms smaller
#print axioms tree
#print axioms shifted
#print axioms no_rate
#print axioms wide
#print axioms height_nine
end CollatzConjecture.PowerPairedThird

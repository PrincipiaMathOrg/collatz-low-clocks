import Collatz.Ledger.PowerPairedOffsetFour

/-!
# Offset columns on the unchanged strict tree

The long-column test works at every ordinary meeting of every
target. At 6w+1, a residue of w and a comparison of two powers
suffice. The four-step case uses the actual larger join intervals.
-/
namespace CollatzConjecture.PowerPairedOffset
open PowerPairedLists (Cross Earlier Goal)
open PowerPairedThird (Tree inv early minfail prior)
open PowerShortWitness (Missing)
open PowerPairedHeight (Index)
open PowerAdjacentRules (Slot)
open PowerLeftRay (iterate)

set_option maxHeartbeats 5400000
set_option maxRecDepth 64000
variable {d b a y x z m w u c e f n h v r k l B p q j : ℕ} {t : Slot → ℕ}

theorem meet (hi : 1 < m) (o : w%2=1) (out : Goal x z m y t w u c e f n)
    (lo : 2≤l) (s : (3^l*h)%4=1) (g : (2^l*h)%3=1)
    (clock :
      (shortcutStep^[p] n=shortcutStep^[q] (3^l*h-1) ∧
         2^l*h < 12*w+4 ∧ (h < m ∨ 9≤l)) ∨
      (shortcutStep^[p] n=shortcutStep^[q] (3*(3^l*h)-1) ∧
         2^l*h < 3*w+1 ∧ (h < m ∨ 7≤l))) :
    Cross d b a y x z m t w u c e f := by
  by_contra no
  have i:=minfail hi no
  have j : Missing (Tree d b a x z m t w u c e f) w :=
    ⟨o,.start (.inl rfl),fun n => no ⟨_,.inr (.inr ⟨w,.inl rfl,rfl⟩),n⟩,.last (.inl rfl)⟩
  apply no
  refine ⟨n,out,(iterate inv p n).mpr ?_⟩
  rcases clock with ⟨v,r,a₀|a₀⟩|⟨v,r,a₀⟩
  · rw [v]
    exact (iterate inv _ _).mp (small inv i early lo s g r a₀)
  · rw [v]
    exact (iterate inv _ _).mp (long inv i early j a₀ s g r)
  have z : h < m := by
    rcases a₀ with h|h₀
    · exact h
    have k : 128*h≤2^l*h :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h₀)
    have b₀:=PowerPairedThird.bound inv i early j
    unfold PowerPairedClearance.Bound at b₀
    have a₁:=PowerTriplingBand.large inv i
    omega
  have ph:=i.earlier h (by
    by_contra! bad
    rw [show h=0 by omega,mul_zero] at g
    omega) z
  rw [v]
  exact (iterate inv _ _).mp (extra inv early (by omega) rfl g r ph
    (small inv i early lo s g (by omega) z))

theorem cross (hi : 1 < m) (o : w%2=1) (a₀ : 2≤B) (d₀ : 5≤l)
    (r : 2^B*(6*w+1)+1=3^l*h) (p : 2^(B+l)≤2*3^l) (g : (2^l*h)%3=1) :
    Cross d b a y x z m t w u c e f := by
  by_contra no
  have j : Missing (Tree d b a x z m t w u c e f) w :=
    ⟨o,.start (.inl rfl),fun n => no ⟨_,.inr (.inr ⟨w,.inl rfl,rfl⟩),n⟩,.last (.inl rfl)⟩
  exact close inv (minfail hi no) early j a₀ d₀ r p g

/-- One finite check at a representative certifies the whole progression. -/
theorem progression (hi : 1 < m) (o : w%2=1) (a₀ : 2≤B) (d₀ : 5≤l)
    (s : w=3^l*j+v) (r : 2^B*(6*v+1)+1=3^l*h)
    (p : 2^(B+l)≤2*3^l) (g : (2^l*h)%3=1) :
    Cross d b a y x z m t w u c e f := by
  apply cross hi o a₀ d₀ (h:=h+6*2^B*j) _ p
  · rw [mul_add,show 2^l*(6*2^B*j)=3*(2*2^B*j*2^l) by ring]
    omega
  rw [s]
  calc
    _ = 2^B*(6*v+1)+1+3^l*(6*2^B*j) := by ring
    _ = _ := by rw [r,mul_add (3^l)]

/-- The price comparison at the fourth level is on 3v, not on w. -/
theorem four (hi : 1 < m) (o : w%2=1) (s : 2*w=27*v+3) (a₀ : v%3=0)
    (pay : (m≤3*v → Tree d b a x z m t w u c e f (3*v)) ∨
      ∃ (flag : Bool) (k h r : ℕ), 0<k ∧ h%2=1 ∧ v=3^k*h ∧ Index flag k h r ∧
        Earlier m w u c r ∧ (flag=true ∨ k%2=1 ∨ 3*v<4*m+3)) :
    Cross d b a y x z m t w u c e f := by
  by_contra no
  have j : Missing (Tree d b a x z m t w u c e f) w :=
    ⟨o,.start (.inl rfl),fun n => no ⟨_,.inr (.inr ⟨w,.inl rfl,rfl⟩),n⟩,.last (.inl rfl)⟩
  have i:=minfail hi no
  have d₀:=debt inv i early j s a₀
  rcases pay with p|⟨_,_,_,_,l,t₀,h₀,g,a₁,b₁⟩
  · exact d₀.due (p d₀.low)
  exact d₀.no_index inv i early prior l t₀ h₀ g a₁ b₁

theorem below (hi : 1 < m) (o : w%2=1) (s : w%81=42) (g : 2*w<9*m+3) :
    Cross d b a y x z m t w u c e f :=
  four hi o (v:=(2*w-3)/27) (by omega) (by omega) (.inl (fun _ => by omega))

/-- Both third-height orientations project to the surviving trit 366 mod 729. -/
theorem third (hi : 1 < m) (s : w=13122*j+11301 ∨ w=13122*j+12759) :
    Cross d b a y x z m t w u c e f := by
  rcases s with s|s
  · apply four hi (by omega) (v:=27*(36*j+31)) (by omega) (by omega)
    exact .inr ⟨true,3,36*j+31,(1024*(36*j+31)-1)/9,by decide,by omega,by norm_num,
      by change 9*_+1=4^4*(4*(36*j+31)); norm_num; omega,.inl (by omega),.inl rfl⟩
  apply four hi (by omega) (v:=27*(36*j+35)) (by omega) (by omega)
  exact .inr ⟨false,3,36*j+35,(512*(36*j+35)-1)/9,by decide,by omega,by norm_num,
    by change 9*_+1=4^4*(2*(36*j+35)); norm_num; omega,.inl (by omega),.inr (.inl rfl)⟩

#print axioms meet
#print axioms cross
#print axioms progression
#print axioms four
#print axioms below
#print axioms third
end CollatzConjecture.PowerPairedOffset

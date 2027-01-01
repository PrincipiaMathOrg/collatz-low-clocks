import Collatz.Ledger.PowerDelayedCentre

/-!
# An infinite family missed by every initial integral signed entry

The comparison near X = -5/3 is paid after one positive return. For
the exhibited inputs, even the first arm cannot have an admissible
integral centre before that return, at any precision. This separates
two constructions, with no assertion of prior activity of an input.
-/
namespace CollatzConjecture.PowerDelayedExample
open PowerSignedLifts (Entry need level)
open PowerCofactorRank (line X)
open PowerDoorOrder (rank)
open Row314CommonRank (Below)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 500000
set_option maxRecDepth 50000
set_option exponentiation.threshold 8192

variable {t n m H a : ℕ} {P : ℕ → Prop}

private theorem rew {x y : ℕ} (eq : 3*x+5=4*y) :
    ∃ w, x=1+4*w ∧ (1+3^1*w)+1=y := by
  exact ⟨x/4,by omega,by omega⟩

private theorem split {t : ℕ} (h : 2^65 ∣ 3*X t+5) :
    ∃ w, X t=1+4*w ∧ 2^63 ∣ (1+3^1*w)+1 := by
  obtain ⟨u,e⟩:=h
  rw [show 2^65=(4:ℕ)*2^63 by decide,Nat.mul_assoc] at e
  obtain ⟨w,b,j⟩:=rew e
  exact ⟨w,b,u,j⟩

/-- No restriction on the high factor in the payment. -/
theorem pay (h : 2^65 ∣ 3*X t+5) (i : Inv P) (l : Below rank P (line t)) : Q P (line t) := by
  obtain ⟨w,b,j⟩:=split h
  have f : Entry 1 0 63 := by
    refine ⟨0,1,1,1,by unfold PowerSignedEntry.Cycle; decide,rfl,by decide,by decide⟩
  have g : Entry (3*1+2) 1 63 := by
    refine ⟨0,5,3,2,by unfold PowerSignedEntry.Cycle; decide,rfl,by decide,by decide⟩
  exact PowerDelayedCentre.pay (q:=1) (w:=w) b f g j
    (fun h => (by decide : ¬((4:ℕ)^1*(1+1)=3^1*58544 ∨ 4^1*(1+1)=3^1*137276)) h.2) i l

private theorem mod_four {t w : ℕ} (e : X t=1+4*w) : t%4=1 := by
  have c : (506+19683*t)%4=(1+4*w)%4 := congrArg (fun n : ℕ => n%4) e
  rw [Nat.add_mul_mod_self_left,Nat.add_mod,Nat.mul_mod] at c
  change (2+(3*(t%4))%4)%4=1 at c
  omega

private theorem first_row (s : ℕ) :
    PowerSignedBoundary.Coordinates (line (4*s+1)) 0 1 (2*s+1) := by
  refine ⟨by decide,by decide,by omega,?_⟩
  unfold PowerSignedDepth.addr line
  have h : 2^0*(2^1*(2*s+1)-1)=4*s+1 := by omega
  rw [h]

private theorem depth_of_mod (r : t%4=1) : ¬PowerHubRank.Cut (line t) := by
  have row : t=4*(t/4)+1 := by omega
  rw [row]
  obtain ⟨_,_,o,b⟩:=first_row (t/4)
  rintro ⟨j,k,z,⟨_,p,r,g⟩,l⟩
  obtain ⟨rfl,rfl,_⟩:=PowerSignedDepth.unique p r (by decide : 0<1) o (g.symm.trans b)
  exact (show 1<(PowerHubPaths.route 0).level by decide).not_ge l

theorem outside_depth (h : 2^65 ∣ 3*X t+5) : ¬PowerHubRank.Cut (line t) := by
  obtain ⟨w,e,_⟩:=split h
  exact depth_of_mod (mod_four e)

theorem no_initial (h : 65 ≤ n) (small : a ≤ 2^30) (e : 3*X t+5=a*2^n)
    (f : Entry m 0 H) : ¬2^H ∣ X t+m := by
  rintro ⟨u,v⟩
  have p : 0<u := by
    by_contra! no
    rw [show u=0 by omega,mul_zero] at v
    unfold X at v
    omega
  have b:=PowerClockBudget.small f p (x:=X t) (by simpa using v)
  have l:=Nat.mul_le_mul_right (2^n) small
  obtain ⟨j,k⟩:=PowerSignedLifts.size f
  have hn:=Nat.pow_le_pow_right (show 0<2 by decide) h
  have hj:=Nat.pow_le_pow_right (show 0<2 by decide) j
  have d : 2^H ∣ 3*X t+3*m := by rw [←Nat.mul_add,v,Nat.mul_left_comm]; exact dvd_mul_right _ _
  have w:=dvd_trans (Nat.pow_dvd_pow (2:ℕ) (min_le_left H n)) d
  have x:=dvd_trans (Nat.pow_dvd_pow (2:ℕ) (min_le_right H n))
    (show 2^n ∣ 3*X t+5 by rw [e]; exact dvd_mul_left _ _)
  have eq : 3*X t+3*m ≡ 3*X t+5 [MOD 2^(min H n)] := by
    change (3*X t+3*m)%_= (3*X t+5)%_
    rw [Nat.mod_eq_zero_of_dvd w,Nat.mod_eq_zero_of_dvd x]
  have fin:=Nat.ModEq.add_left_cancel' (3*X t) eq
  change (3*m)%_ = 5%_ at fin
  have v1 : 3*m < 2^(min H n) := by
    rcases le_total H n with y|y
    · rw [min_eq_left y]; omega
    rw [min_eq_right y]; omega
  have v2 : 5 < 2^(min H n) := by
    have z:=Nat.pow_le_pow_right (show 0<2 by decide) (show 40 ≤ min H n by omega)
    omega
  rw [Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2] at fin
  omega

private theorem chooseFactor (n : ℕ) : ∃ a, 0 < a ∧ a≤2^30 ∧ a*2^n ≡ 1523 [MOD 59049] := by
  let v:=1523*29525^n
  have b : (29525:ℕ)*2 ≡ 1 [MOD 59049] := by decide +kernel
  have p:=b.pow n
  rw [Nat.mul_pow,one_pow] at p
  have c : v*2^n ≡ 1523 [MOD 59049] := by
    unfold v
    rw [Nat.mul_assoc]
    simpa using Nat.ModEq.mul_left 1523 p
  refine ⟨v%59049+59049,by omega,by omega,?_⟩
  have h : v%59049+59049 ≡ v [MOD 59049] := by
    change (v%59049+59049)%59049=v%59049
    omega
  exact (h.mul_right (2^n)).trans c

/-- There is a new example at every scale n≥65 with a bounded high factor. -/
theorem family (n : ℕ) (l : 65 ≤ n) :
    ∃ t a, 0 < a ∧ a≤2^30 ∧ 3*X t+5=a*2^n ∧ 2^65 ∣ 3*X t+5 ∧
      (∀ m H, Entry m 0 H → ¬2^H ∣ X t+m) ∧ ¬PowerHubRank.Cut (line t) ∧
      ∀ P : ℕ → Prop, Row314CriticalTransfer.Inv P → Below rank P (line t) → Q P (line t) := by
  obtain ⟨a,ap,sm,h⟩:=chooseFactor n
  change (a*2^n)%59049=1523 at h
  let t:=a*2^n/59049
  have e : 3*X t+5=a*2^n := by
    have b:=Nat.mod_add_div (a*2^n) 59049
    rw [h] at b
    unfold X t
    omega
  have d : 2^65 ∣ 3*X t+5 := by rw [e]; exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 l) _
  exact ⟨t,a,ap,sm,e,d,fun _ _ f => no_initial l sm e f,outside_depth d,fun _ => pay d⟩

#print axioms pay
#print axioms outside_depth
#print axioms no_initial
#print axioms family
end CollatzConjecture.PowerDelayedExample

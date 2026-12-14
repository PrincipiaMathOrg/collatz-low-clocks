import Collatz.Community.Ledger.WalletPairedAll
namespace CollatzConjecture.WalletWholeWindow
open WalletPairedWords
abbrev T:=shortcutStep

def Joined (L d r : ℕ) := ∀ i≤L,∀ u,
    T^[d] (r+2^d*u+i)=T^[d] (r+2^d*u)

theorem extend (L d s : ℕ) :
    ∃ f r, d≤f ∧ r ≡ s [MOD 2^d] ∧ Joined L f r :=by
  induction L with
  | zero =>
    refine ⟨d,s,le_rfl,Nat.ModEq.refl _,?_⟩
    intro i hi u
    obtain rfl : i=0 :=by omega
    simp
  | succ L ih =>
    obtain ⟨f,r,le,pre,old⟩:=ih
    let p : Arm := ⟨0,1,by decide⟩
    let q : Arm := ⟨L+1,1,by decide⟩
    have c : WalletPairedAll.Compatible p q :=⟨0,0,rfl⟩
    obtain ⟨k,y,_,win⟩:=WalletPairedAll.every c f r 1 (by decide)
    let R:= r+2^f*y
    have lifts (u : ℕ) : R+2^(k+f)*u = r+2^f*(y+2^k*u) :=by unfold R;rw [pow_add];ring
    have modr : R ≡ r [MOD 2^d] :=by
      apply (Nat.modEq_iff_dvd' (show r≤R by dsimp [R];omega)).mpr _ |>.symm
      simpa [R] using dvd_mul_of_dvd_left (pow_dvd_pow 2 le) y
    refine ⟨k+f,R,by omega,modr.trans pre,?_⟩
    intro i hi u
    rw [lifts]
    by_cases less : i≤L
    · rw [Function.iterate_add_apply,Function.iterate_add_apply,old i less]
    obtain rfl : i=L+1 :=by omega
    simpa [p,q,val,T,Nat.add_comm (L+1)] using (win u).symm

private theorem back_three (n : ℕ) (dvd : 3∣T n) : Even n ∧ 3∣n :=by
  rcases dvd with ⟨w,eq⟩
  by_cases h : Even n
  · obtain ⟨u,hu⟩:=h
    rw [T,shortcutStep,if_pos (show Even n from ⟨u,hu⟩)] at eq
    exact ⟨⟨u,hu⟩,⟨2*w,by omega⟩⟩
  rw [T,shortcutStep,if_neg h] at eq
  rw [Nat.even_iff] at h
  omega

theorem endpoint (d n : ℕ) (hit : 3 ∣ T^[d] n) : 3∣n ∧ shortcutOddCount d n=0 :=by
  induction d generalizing n with
  | zero => exact ⟨hit,rfl⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply] at hit
    obtain ⟨div,zero⟩:=ih _ hit
    obtain ⟨even,base⟩:=back_three _ div
    exact ⟨base,by simpa [shortcutOddCount,even,T] using zero⟩

theorem lower (n j : ℕ) : n≤2^j*shortcutStep^[j] n :=by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    have some : n≤2*shortcutStep n :=by
      unfold shortcutStep
      split <;> rename_i h
      · obtain ⟨u,hu⟩:=h;omega
      · have h' : n%2=1 :=by rw [Nat.even_iff] at h;omega
        omega
    rw [Function.iterate_succ_apply,pow_succ]
    calc n ≤ 2*shortcutStep n :=some
         _ ≤ 2*(2^j*shortcutStep^[j] (shortcutStep n)) :=Nat.mul_le_mul_left _ (ih _)
         _ = _ :=by ring

theorem halves (j n : ℕ) : T^[j] (2^j*n)=n :=by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply,pow_succ',Nat.mul_assoc]
    have even : Even (2*(2^j*n)) :=⟨2^j*n,by omega⟩
    rw [T,shortcutStep,if_pos even,Nat.mul_div_cancel_left _ (by decide)]
    exact ih

#print axioms extend
#print axioms endpoint
end CollatzConjecture.WalletWholeWindow

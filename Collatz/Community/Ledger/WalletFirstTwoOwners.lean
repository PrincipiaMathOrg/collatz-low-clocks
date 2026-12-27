import Collatz.Community.Ledger.WalletOwnerPacking
import Collatz.Community.Ledger.WalletTwoOwnerMinimum
namespace CollatzConjecture.WalletFirstTwoOwners
open Row314CommonRank (Guard parent)
open OriginalPaidRayResidual (Merged)
open WalletConvergentOwners (Valid Admits)

private abbrev Upper (b : ℕ) := b=7732018 ∨ b=1110322 ∨ b=22834 ∨ b=13045042

private theorem screen : ∀ i : Fin 2305, ∀ x : Fin 2,
    let a : ℕ:=if x.val=0 then 6706 else 11314
    let n:=a*i.val
    let d:=i.val-1152
    let b:=n/d
    1152 < i.val → n < 15457330 → n%d=0 → b%2304=2098 →
      Upper b :=by decide +kernel

private theorem merged_low {a : ℕ} (p : a=2098 ∨ a=4402 ∨ a=9010) : Merged a :=by
  rcases p with rfl|rfl|rfl
  · exact ⟨28,by decide +kernel⟩
  · exact ⟨89,by decide +kernel⟩
  · exact ⟨44,by decide +kernel⟩

private theorem merged_high {b : ℕ} (p : b=7732018 ∨ b=1110322 ∨ b=22834 ∨ b=13045042) : Merged b :=by
  rcases p with rfl|rfl|rfl|rfl
  · exact ⟨65,by decide +kernel⟩
  · exact ⟨92,by decide +kernel⟩
  · exact ⟨85,by decide +kernel⟩
  · exact ⟨46,by decide +kernel⟩

theorem lodiv {h k M : ℕ} (ha : Valid h) (hb : Valid k) (order : h < k)
    (mp : 0 < M) (da : parent h∣M) (db : parent k∣M) : 15457330 ≤ M :=by
  by_contra! small
  obtain ⟨i,mi⟩:=da
  obtain ⟨j,mj⟩:=db
  let a:=parent h
  let b:=parent k
  have ar : a%2304=2098 :=by have :=ha.2.1;unfold a parent;omega
  have br : b%2304=2098 :=by have :=hb.2.1;unfold b parent;omega
  have ab : a < b :=by unfold a b parent;omega
  have jp : 0 < j :=by
    by_contra! no
    have z : j=0 :=by omega
    rw [z,Nat.mul_zero] at mj
    omega
  have eq : i*parent h=j*parent k :=by simpa [Nat.mul_comm] using (mi.symm.trans mj)
  have ji : j < i :=by
    by_contra! rev
    have step := (Nat.mul_le_mul_left a rev).trans_lt (Nat.mul_lt_mul_of_pos_right ab jp)
    change a*i < b*j at step
    have same : a*i=b*j:=mi.symm.trans mj
    omega
  have residues:=WalletOwnerPacking.residue ha.2.1 hb.2.1 eq
  have imin : 1153 ≤ i :=by omega
  have aprice : a*1153 ≤ M := (Nat.mul_le_mul_left a imin).trans_eq mi.symm
  have alist : a=2098 ∨ a=4402 ∨ a=6706 ∨ a=9010 ∨ a=11314 :=by omega
  have good : a=6706 ∨ a=11314 :=by
    rcases alist with t|t|t|t|t
    · exact False.elim (ha.2.2.2.1 (merged_low (Or.inl t)))
    · exact False.elim (ha.2.2.2.1 (merged_low (Or.inr (Or.inl t))))
    · exact Or.inl t
    · exact False.elim (ha.2.2.2.1 (merged_low (Or.inr (Or.inr t))))
    · exact Or.inr t
  have ai : a*i=M :=mi.symm
  have lim : i < 2305 :=by rcases good with e|e <;> rw [e] at ai <;> omega
  have jd : i-1152=j :=by omega
  have mod : M%j=0 := Nat.mod_eq_zero_of_dvd ⟨b,by simpa only [Nat.mul_comm] using mj⟩
  have q : M/j=b :=by rw [mj];exact Nat.mul_div_cancel _ jp
  let idx : Fin 2305 := ⟨i,lim⟩
  have high : b=7732018 ∨ b=1110322 ∨ b=22834 ∨ b=13045042 :=by
    rcases good with e|e
    · have test:=screen idx 0
      change 1152 < i → 6706*i < 15457330 → (6706*i)%(i-1152)=0 → (6706*i/(i-1152))%2304=2098 → Upper (6706*i/(i-1152)) at test
      rw [←e,ai,jd,q] at test
      exact test (by omega) small mod br
    · have test:=screen idx 1
      change 1152 < i → 11314*i < 15457330 → (11314*i)%(i-1152)=0 → (11314*i/(i-1152))%2304=2098 → Upper (11314*i/(i-1152)) at test
      rw [←e,ai,jd,q] at test
      exact test (by omega) small mod br
  exact hb.2.2.2.1 (merged_high high)

private theorem guard_of {h : ℕ} (one : ¬64∣46+162*h) (two : ¬128∣56+216*h)
    (three : (3*(82+288*h)-278)%4194304≠0) : Guard h :=by
  intro bad
  rcases bad with a|b|⟨g,w,eq,_⟩
  · exact one a
  · exact two b
  · have small : 4^11∣(3*(82+288*h)-278) :=by
      apply dvd_trans (pow_dvd_pow 4 (show 11 ≤ g+11 by omega))
      exact ⟨w,by change 3*(82+288*h)=278+4^(g+11)*w at eq;omega⟩
    exact three (Nat.mod_eq_zero_of_dvd small)

theorem first : Valid 23 :=
  ⟨guard_of (by decide) (by decide) (by decide),by decide,by decide,
    WalletTwoCycleWall.opposite (J:=97) (by decide +kernel) (by decide +kernel),
    ⟨96,by decide +kernel⟩,⟨97,by decide +kernel⟩⟩
theorem second : Valid 53671 :=
  ⟨guard_of (by decide) (by decide) (by decide),by decide,by decide,
    WalletTwoCycleWall.opposite (J:=77) (by decide +kernel) (by decide +kernel),
    ⟨78,by decide +kernel⟩,⟨77,by decide +kernel⟩⟩

theorem threshold {L s : ℕ} (lp : 0 < L) :
    (∃ h k,h < k ∧ Valid h ∧ Valid k ∧ Admits L s (fun i=>i=h ∨ i=k)) ↔ 188505 ≤ s :=by
  constructor
  · rintro ⟨h,k,order,va,vb,wallet⟩
    have money:=(WalletTwoOwnerMinimum.pair lp va vb).mp wallet
    have low:=lodiv (M:=Nat.lcm (parent h) (parent k)) va vb order (Nat.lcm_pos (by unfold parent;omega) (by unfold parent;omega)) (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_right ..)
    omega
  · intro enough
    refine ⟨23,53671,by decide,first,second,(WalletTwoOwnerMinimum.pair lp first second).mpr ?_⟩
    change 15457330 ≤ 82*s;omega

#print axioms lodiv
#print axioms threshold
end CollatzConjecture.WalletFirstTwoOwners

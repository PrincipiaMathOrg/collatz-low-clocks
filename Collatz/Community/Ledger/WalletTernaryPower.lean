import Mathlib.RingTheory.ZMod.UnitsCyclic
namespace CollatzConjecture.WalletTernaryPower

theorem large (k a H : ℕ) (unit : k=0 ∨ ¬3∣a) :
    ∃ e,H ≤ e ∧ 2^e ≡ a [MOD 3^k] :=by
  classical
  cases k with
  | zero => exact ⟨H,le_rfl,by simp [Nat.ModEq,Nat.mod_one]⟩
  | succ n =>
    have cop : a.Coprime (3^(n+1)) :=Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (unit.resolve_left (by omega))).symm
    have bound : 3≤3^(n+1) := by simpa using (Nat.pow_le_pow_right (by decide : 0<3) (show 1≤n+1 by omega))
    letI : Fact (1<3^(n+1)) :=⟨by omega⟩
    let R:=ZMod (3^(n+1))
    let g : Rˣ :=ZMod.unitOfCoprime 2 (Nat.Coprime.pow_right _ (by decide))
    let w : Rˣ :=ZMod.unitOfCoprime a cop
    have raw : orderOf (-2:R) = 3^n :=by
      convert ZMod.orderOf_one_add_mul_prime (by decide : Nat.Prime 3) (by decide) (-1) (by decide) n using 2
      push_cast;ring
    have two : orderOf (-1:Rˣ) = 2 :=by
      have m : 3≤3^(n+1) := by simpa using (Nat.pow_le_pow_right (by decide : 0<3) (show 1≤n+1 by omega))
      rw [Units.orderOf_neg_one,ZMod.ringChar_zmod_n,if_neg (by omega)]
    have minus : orderOf (-g) = 3^n :=by
      rw [←orderOf_units]
      simpa [g,R] using raw
    have form : (-1:Rˣ)*(-g)=g :=by simp
    have ord : orderOf g = 2*3^n :=by
      rw [←form, (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime, two,minus]
      rw [two,minus];exact Nat.Coprime.pow_right _ (by decide)
    have full : Subgroup.zpowers g=⊤ :=by
      rw [←Subgroup.card_eq_iff_eq_top,Nat.card_zpowers,ord,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]
      simp [Nat.mul_comm]
    have iw : w∈Subgroup.zpowers g := full ▸ Subgroup.mem_top _
    obtain ⟨i,hi⟩ := (Submonoid.mem_powers_iff _ _).mp ((isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr iw)
    let e:=i+orderOf g*H
    have op : 0<orderOf g := orderOf_pos _
    have lower : H≤e :=by
      have : H≤orderOf g*H :=Nat.le_mul_of_pos_left _ op
      dsimp [e];omega
    have hit : g^e=w :=by simpa only [e,pow_add g i _,pow_mul g (orderOf g) H,pow_orderOf_eq_one,one_pow,mul_one] using hi
    have cast : (((2^e:ℕ):ZMod (3^(n+1))))=(a:ZMod (3^(n+1))) :=by
      simpa [g,w,R] using congrArg (fun x:Rˣ=>(x:R)) hit
    exact ⟨e,lower,(ZMod.natCast_eq_natCast_iff ..).mp cast⟩
theorem scaled (k a b H : ℕ) (au : k=0 ∨ ¬3∣a) (bu : ¬3∣b) :
    ∃ e,H≤e ∧ 2^e*b ≡ a [MOD 3^k] :=by
  obtain ⟨i,_,one⟩:=large k b 0 (Or.inr bu)
  obtain ⟨j,big,two⟩:=large k a (H+i) au
  refine ⟨j-i,by omega,?_⟩
  have h:=one.symm.mul_left (2^(j-i))
  rw [←pow_add,show j-i+i=j by omega] at h
  exact h.trans two
#print axioms scaled
#print axioms large
end CollatzConjecture.WalletTernaryPower

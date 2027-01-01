import Collatz.Community.Ledger.SymbolicMergerClocks

namespace CollatzConjecture.SymbolicMergerOrientedCleanupNow
open SymbolicMergerClocks
open private factor_two from Collatz.Community.Ledger.SymbolicMergerClocks
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000

/-- A nonterminal block pays its full clock at exponent 17/8. -/
private theorem block_product (P w n c : ℕ) (hp : 0<P)
    (h : P*w≤c*n) (hc : c^17≤P^9) :
    P^8*w^17≤n^17 := by
  have hh := Nat.pow_le_pow_left h 17
  rw [mul_pow,mul_pow] at hh
  have hh' : P^9*(P^8*w^17)≤P^9*n^17 := by
    calc
      _ = P^17*w^17 := by ring
      _ ≤ c^17*n^17 := hh
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  by_contra! bad
  have hl := Nat.mul_lt_mul_of_pos_left bad (show 0<P^9 by positivity)
  omega

private theorem pow8 (k : ℕ) (hk : 1≤k) : 8≤(2:ℕ)^(k+2) := by
  have h := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) (show 3≤k+2 by omega)
  simpa using h

/-- At unit slope we are free to reverse the orientation. Choose the
odd block with at least one internal even tick, including for n=3 mod 4.
The resulting nonterminal shifted offset is amortized. -/
theorem oriented_block (n : ℕ) (hn : 3≤n) :
    ∃ l w : ℕ, w<n ∧
      (w≤1 → 2^l≤8*(n-1)) ∧
      (2≤w → (2^l)^8*(w-1)^17≤(n-1)^17) ∧
      ∀ H : ℕ, At 0 (w:ℤ) H → At 0 (n:ℤ) (H+l) := by
  let e := n/2
  by_cases he : n%2=0
  · have hn' : n=2*e := by dsimp [e];omega
    have ep : 2≤e := by omega
    have pay : (2:ℕ)^8*(e-1)^17≤(n-1)^17 := by
      apply block_product 2 (e-1) (n-1) 1 (by decide)
      · omega
      · decide
    refine ⟨1,e,by omega,fun h=>by omega,fun _=>pay,?_⟩
    intro H h
    have eq : (n:ℤ)=2*(e:ℤ) := by exact_mod_cast hn'
    rw [eq]
    exact double 0 H _ h
  · have hn' : n=2*e+1 := by dsimp [e];omega
    by_cases ee : e%2=0
    · have n5 : 5≤n := by omega
      obtain ⟨k,u,hu,hf⟩ := factor_two (3*e+2) (by omega)
      have hk : 1≤k := by
        by_contra! bad
        have eq : k=0 := by omega
        simp [eq] at hf
        omega
      let w := u/2
      let P : ℕ := 2^(k+2)
      have uw : u=2*w+1 := by dsimp [w];omega
      have hP : P=4*2^k := by dsimp [P];rw [pow_add];ring
      have hp : 8≤P := pow8 k hk
      have hbalance : P*w+2*2^k=3*n+1 := by
        calc
          _ = 2*(2^k*u) := by rw [hP,uw];ring
          _ = 2*(3*e+2) := by rw [←hf]
          _ = _ := by omega
      have Pc : P≤8*(n-1) := by omega
      have hlt : w<n := by
        by_contra! bad
        have hh := Nat.mul_le_mul hp bad
        omega
      have pay (hw : 2≤w) : P^8*(w-1)^17≤(n-1)^17 := by
        have hmul : P*(w-1)+P=P*w := by
          calc
            _ = P*(w-1)+P*1 := by rw [Nat.mul_one]
            _ = _ := by rw [←Nat.mul_add,show w-1+1=w by omega]
        have hprod : P*(w-1)≤3*(n-1) := by omega
        apply block_product P (w-1) (n-1) 3 (by omega) hprod
        exact (by decide : (3:ℕ)^17≤8^9).trans (Nat.pow_le_pow_left hp 9)
      refine ⟨k+2,w,hlt,fun _=>Pc,pay,?_⟩
      intro H h
      have h1 := lower_q 0 H (w:ℤ) h
      have e1 : (3:ℤ)^0+2*(w:ℤ)=(u:ℤ) := by norm_num;omega
      rw [e1] at h1
      have h2 := many_even 1 (H+1) k (u:ℤ) h1
      have e2 : (2:ℤ)^k*(u:ℤ)=3*(e:ℤ)+2 := by exact_mod_cast hf.symm
      rw [e2] at h2
      have h3 := offset_odd (H+1+k) (e:ℤ) h2
      have e3 : 2*(e:ℤ)+1=(n:ℤ) := by omega
      rw [e3] at h3
      convert h3 using 1 <;> omega
    · obtain ⟨k,u,hu,hf⟩ := factor_two (3*e+1) (by omega)
      have hk : 1≤k := by
        by_contra! bad
        have eq : k=0 := by omega
        simp [eq] at hf
        omega
      let w := u/2+1
      let P : ℕ := 2^(k+2)
      have uw : u+1=2*w := by dsimp [w];omega
      have wp : 1≤w := by dsimp [w];omega
      have hP : P=4*2^k := by dsimp [P];rw [pow_add];ring
      have hp : 8≤P := pow8 k hk
      have hbalance : P*w=3*n-1+2*2^k := by
        calc
          _ = 2*(2^k*(u+1)) := by rw [hP,uw];ring
          _ = 2*(2^k*u)+2*2^k := by ring
          _ = 2*(3*e+1)+2*2^k := by rw [←hf]
          _ = _ := by omega
      have hPw : P≤P*w := by
        simpa only [mul_one] using Nat.mul_le_mul_left P wp
      have Pc : P≤8*(n-1) := by omega
      have hlt : w<n := by
        by_contra! bad
        have hh := Nat.mul_le_mul hp bad
        omega
      have pay (hw : 2≤w) : P^8*(w-1)^17≤(n-1)^17 := by
        have hmul : P*(w-1)+P=P*w := by
          calc
            _ = P*(w-1)+P*1 := by rw [Nat.mul_one]
            _ = _ := by rw [←Nat.mul_add,show w-1+1=w by omega]
        have hprod : P*(w-1)≤3*(n-1) := by omega
        apply block_product P (w-1) (n-1) 3 (by omega) hprod
        exact (by decide : (3:ℕ)^17≤8^9).trans (Nat.pow_le_pow_left hp 9)
      refine ⟨k+2,w,hlt,fun _=>Pc,pay,?_⟩
      intro H h
      have h1 := lower_q 0 H (-(w:ℤ)) (reverse H _ h)
      have e1 : (3:ℤ)^0+2*(-(w:ℤ))=-(u:ℤ) := by norm_num;omega
      rw [e1] at h1
      have h2 := many_even 1 (H+1) k (-(u:ℤ)) h1
      have ec : (2:ℤ)^k*(u:ℤ)=3*(e:ℤ)+1 := by exact_mod_cast hf.symm
      have e2 : (2:ℤ)^k*(-(u:ℤ))=3*(-((e:ℤ)+1))+2 := by
        rw [mul_neg,ec];ring
      rw [e2] at h2
      have h3 := offset_odd (H+1+k) (-((e:ℤ)+1)) h2
      have e3 : 2*(-((e:ℤ)+1))+1=-(n:ℤ) := by omega
      rw [e3] at h3
      have h4 := reverse (H+1+k+1) (-(n:ℤ)) h3
      rw [neg_neg] at h4
      convert h4 using 1 <;> omega

private theorem small (n : ℕ) (hn : n≤1) :
    ∃ H : ℕ, H≤3 ∧ At 0 (n:ℤ) H := by
  by_cases h : n=0
  · subst n
    exact ⟨0,by decide,zero⟩
  · have h1 : n=1 := by omega
    subst n
    have hA : At 1 1 1 := by simpa using lower_q 0 0 0 zero
    have hB : At 1 2 2 := by simpa using many_even 1 1 1 1 hA
    exact ⟨3,by decide,by simpa using offset_odd 2 0 hB⟩

/-- Whole-cylinder unit-slope cleanup with exponent 17/8 instead
of 5. Both signed orientations are allowed only at relative slope zero. -/
theorem oriented_cleanup_nat (n : ℕ) :
    ∃ H : ℕ, At 0 (n:ℤ) H ∧ 2^(8*H)≤2^39*(max 1 (n-1))^17 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n≤1
    · obtain ⟨H,hH,hh⟩ := small n hn
      have hn' : max 1 (n-1)=1 := max_eq_left (by omega)
      refine ⟨H,hh,?_⟩
      rw [hn',one_pow,mul_one]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · by_cases h2 : n=2
      · subst n
        obtain ⟨H,hH,hh⟩ := small 1 (by decide)
        have ha : At 0 (2:ℤ) (H+1) := by simpa using double 0 H 1 hh
        refine ⟨H+1,ha,?_⟩
        have hle : 8*(H+1)≤39 := by omega
        simpa using Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hle
      · have hn3 : 3≤n := by omega
        have hn' : max 1 (n-1)=n-1 := max_eq_right (by omega)
        obtain ⟨l,w,hlt,hsmall,hpay,go⟩ := oriented_block n hn3
        by_cases hw : w≤1
        · obtain ⟨H,hH,hh⟩ := small w hw
          refine ⟨H+l,go H hh,?_⟩
          rw [hn']
          have hP : (2:ℕ)^H*2^l≤64*(n-1) := by
            have ha : (2:ℕ)^H≤8 := by
              have ha := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hH
              simpa using ha
            calc
              _ ≤ 8*(8*(n-1)) := Nat.mul_le_mul ha (hsmall hw)
              _ = _ := by ring
          have hpow := Nat.pow_le_pow_left hP 8
          have hpow' : (2:ℕ)^(8*(H+l))≤2^48*(n-1)^8 := by
            calc
              _ = (2^H*2^l)^8 := by rw [←pow_add,←pow_mul];congr 1;omega
              _ ≤ (64*(n-1))^8 := hpow
              _ = _ := by rw [mul_pow];norm_num
          have h9 : (2:ℕ)^9≤(n-1)^9 := Nat.pow_le_pow_left (by omega) _
          calc
            _ ≤ _ := hpow'
            _ = 2^39*(2^9*(n-1)^8) := by ring
            _ ≤ 2^39*((n-1)^9*(n-1)^8) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h9)
            _ = _ := by rw [←pow_add]
        · obtain ⟨H,hh,hcost⟩ := ih w hlt
          have hw' : max 1 (w-1)=w-1 := max_eq_right (by omega)
          rw [hw'] at hcost
          refine ⟨H+l,go H hh,?_⟩
          rw [hn']
          calc
            _ = 2^(8*H)*(2^l)^8 := by rw [←pow_mul (2:ℕ) l 8,←pow_add];congr 1;omega
            _ ≤ (2^39*(w-1)^17)*(2^l)^8 := Nat.mul_le_mul_right _ hcost
            _ = 2^39*((2^l)^8*(w-1)^17) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ (hpay (by omega))

theorem oriented_cleanup_signed (e : ℤ) :
    ∃ H : ℕ, At 0 e H ∧ 2^(8*H)≤2^39*(max 1 (e.natAbs-1))^17 := by
  cases e with
  | ofNat n => exact oriented_cleanup_nat n
  | negSucc n =>
    obtain ⟨H,hh,hc⟩ := oriented_cleanup_nat (n+1)
    have he : Int.negSucc n=-((n+1:ℕ):ℤ) := by rfl
    refine ⟨H,?_,hc⟩
    rw [he]
    exact reverse H _ hh

#print axioms oriented_block
#print axioms oriented_cleanup_nat
#print axioms oriented_cleanup_signed
end CollatzConjecture.SymbolicMergerOrientedCleanupNow

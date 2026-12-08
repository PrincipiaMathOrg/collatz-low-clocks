import Collatz.Community.Ledger.S3SparseCore

/-! Separate precision for the low-fall pattern search and high-fall
boundary tests. This is a soundness theorem for arbitrary natural inputs,
not a new numerical row or a uniform S3 estimate. Original Alick/Marshall,
C4, physical Run and weighted-budget credits are retained. -/
namespace CollatzConjecture.RiseSplit
open Collatz.TwoRise RiseSparse.Kernel RiseSparse.Eval RiseSparse.Blocks
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

theorem source_cofactor_lt {N a t : ℕ} (ha : a<N)
    (ht : t%2=1) (hs : 2^a*t≤2^N) : t<2^(N-a) := by
  have h:=a_lt ht hs (Nat.le_of_lt ha)
  have hb : Nat.blt a N=true := by rw [Nat.blt_eq];exact ha
  simpa only [hb,Bool.cond_true,Nat.sub_eq] using h

/-- Low falls need an inverse only through the pattern window.
The available excess budget makes every direct candidate impossible at
this shorter precision. A passing pattern test therefore excludes them. -/
theorem low_fall_excludes {N B a E c t e b u : ℕ}
    (ha : a<N) (hbudget : N+E≤B)
    (hc : 3^a*c%2^((N-a)+E)=1)
    (hp : patOK2 (B+1-a) (N-a) ((N-a)+E) c (c%2^(B+1-a)) E 1=true)
    (ht : t%2=1) (hs : 2^a*t≤2^N) (he : 0<e) (heA : e<N-a)
    (hr : 3^a*t+2^e=2^(e+b)*u+1) (hbad : B+1≤a+b) : False := by
  have htA:=source_cofactor_lt ha ht hs
  have hw:=window_borrow (E:=E) hc hr (Nat.le_of_lt heA) (by omega) (by omega) htA
  simp only [patOK2,lo_eq,p2_eq,Nat.add_eq,Nat.sub_eq,shiftRight_eq'] at hp
  have hd:=patCore2_sound (A:=N-a) (i:=(N-a)-e) hp
    (by omega) (by omega) (Nat.sub_le _ _) hw
  rw [Nat.sub_sub_self (Nat.le_of_lt heA)] at hd
  simp only [dOK,Bool.and_eq_true,Nat.ble_eq,Nat.add_eq] at hd
  omega

/-- The boundary and pattern certificates may use entirely independent
inverse representatives. Both apply to the same physical equation. -/
theorem pair_of_split {N B a E W cL cH z : ℕ}
    (ha : a<N) (hbudget : N+E≤B)
    (hcL : 3^a*cL%2^((N-a)+E)=1)
    (hp : patOK2 (B+1-a) (N-a) ((N-a)+E) cL (cL%2^(B+1-a)) E 1=true)
    (hcH : 3^a*cH%2^W=1) (hcHW : cH<2^W)
    (hbit : cH.testBit ((N-a)+z)=true)
    (hhi : dRange (B+1-a) (N-a) W cH (cH%2^(B+1-a)) (z+1) (N-a)=true) :
    PairCond N B a := by
  intro t e b u ht hs he hr
  apply Nat.le_of_not_lt
  intro hbad
  have htA:=source_cofactor_lt ha ht hs
  by_cases heA : e<N-a
  · exact low_fall_excludes ha hbudget hcL hp ht hs he heA hr (by omega)
  · by_cases hz : (N-a)+z<e
    · exact bit_false hcH hr hcHW hbit (Nat.le_add_right _ _) hz htA
    · have hq:=dRange_sound _ _ hhi (e-(N-a)) (by omega)
      rw [Nat.add_sub_cancel' (by omega : N-a≤e)] at hq
      exact directOK_false (dOK_sound hq) hcH hr rfl rfl rfl rfl (by omega) htA

def inverseCheck (W a c : ℕ) : Bool :=
  Nat.blt 0 W && Nat.blt a (p2 64) && Nat.blt c (p2 W) &&
    Nat.beq (lo (Nat.mul (powLo W 64 3 a 1) c) W) 1

theorem inverseCheck_sound {W a c : ℕ} (h : inverseCheck W a c=true) :
    3^a*c%2^W=1 ∧ c<2^W := by
  simp only [inverseCheck,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,
    lo_eq,p2_eq,Nat.mul_eq] at h
  obtain ⟨⟨⟨hW,hfuel⟩,hcW⟩,hc⟩:=h
  have hp : 1<(2:ℕ)^W := by
    simpa using Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) hW
  rw [powLo_correct W 64 3 a 1 hfuel hp,one_mul,Nat.mod_mul_mod] at hc
  exact ⟨hc,hcW⟩

def lowCheck (N B E a c : ℕ) : Bool :=
  Nat.blt a N && Nat.ble (Nat.add N E) B &&
    inverseCheck (Nat.add (Nat.sub N a) E) a c &&
    patOK2 (Nat.sub (Nat.add B 1) a) (Nat.sub N a)
      (Nat.add (Nat.sub N a) E) c (lo c (Nat.sub (Nat.add B 1) a)) E 1

def highCheck (N B W a c : ℕ) : Bool :=
  inverseCheck W a c &&
    (let A:=Nat.sub N a
     let d:=Nat.sub (Nat.add B 1) a
     let y:=Nat.shiftRight c A
     let z:=lowScan y W 0
     Nat.beq (Nat.land (Nat.shiftRight y z) 1) 1 &&
       dRange d A W c (lo c d) (Nat.add z 1) A)

theorem checks_sound {N B E W a cL cH : ℕ}
    (hL : lowCheck N B E a cL=true) (hH : highCheck N B W a cH=true) :
    PairCond N B a := by
  simp only [lowCheck,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,
    Nat.add_eq,Nat.sub_eq,lo_eq] at hL
  obtain ⟨⟨⟨ha,hbudget⟩,hiL⟩,hp⟩:=hL
  obtain ⟨hcL,_⟩:=inverseCheck_sound hiL
  simp only [highCheck,Bool.and_eq_true,Nat.add_eq,Nat.sub_eq,lo_eq] at hH
  obtain ⟨hiH,hbit,hhi⟩:=hH
  obtain ⟨hcH,hcHW⟩:=inverseCheck_sound hiH
  let A:=N-a
  let z:=lowScan (Nat.shiftRight cH A) W 0
  have hb : cH.testBit (A+z)=true := by
    have hz : (cH >>> A).testBit z=true := by
      rw [Nat.testBit_eq_decide_div_mod_eq,←Nat.shiftRight_eq_div_pow]
      have h:=hbit
      rw [Nat.beq_eq,Nat.land_eq,shiftRight_eq',Nat.and_one_is_mod] at h
      have hm : ((cH >>> A) >>> z)%2=1 := by
        simpa only [A,z,shiftRight_eq'] using h
      simp only [hm,decide_true]
    simpa only [Nat.testBit_shiftRight,Nat.add_comm] using hz
  exact pair_of_split ha hbudget hcL hp hcH hcHW hb hhi

theorem checked_range {N B top h σ E W cL cH : ℕ}
    (hL : lowCheck (N+σ) (B-h) E top cL=true)
    (hH : highCheck (N+σ) (B-h) W top cH=true)
    (hσ : 3*h≤5*σ) (hhB : h≤B) :
    RangeCond N B top (top+h+1) := by
  intro a ha hb haN
  exact block_sound hσ hhB ha (by omega) (checks_sound hL hH)

/- Candidate generation only. inverseCheck independently verifies every
candidate, so no correctness premise about this algorithm is used. -/
def lift (W m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, c => lo c W
  | f+1, b, c => cond (Nat.ble W b) (lo c W)
      (let d:=min W (Nat.add b b)
       let j:=Nat.sub d b
       let v:=lo (Nat.mul (lo m d) c) d
       let q:=Nat.shiftRight (Nat.sub v 1) b
       let z:=lo (Nat.mul (lo c j) q) j
       let upper:=lo (Nat.sub (p2 j) z) j
       lift W m f d (Nat.add c (Nat.shiftLeft upper b)))

def seed (W a : ℕ) : ℕ := lift W (powLo W 64 3 a 1) 64 1 1

theorem prefix_from_power {N K a : ℕ} (haK : a≤K)
    (hp : (3:ℕ)^a≤2^K) : PairCond N (N+K) a := by
  intro t e b u ht hs he hr
  have ho : (3^a*t)%2=1 := by simp [Nat.mul_mod,Nat.pow_mod,ht]
  have hp' : (3:ℕ)^a≤2^(a+(K-a)) := by
    simpa only [Nat.add_sub_cancel' haK] using hp
  have hx:=anchor_height (a:=0) (j:=a) (σ:=K-a) (t:=t) (N:=N)
    hp' (by simpa using hs)
  have hsrc : 3^a*t≤2^(N+(K-a)) := by simpa using hx
  have hrel : (3:ℕ)^0*(3^a*t)+2^e=2^(e+b)*u+1 := by simpa using hr
  have hb:=zero_anchor (N+(K-a)) (3^a*t) e b u ho (by simpa using hsrc) he hrel
  omega

/-- A sharper algebraic prefix, uniform in every source ceiling and
budget. It contains no modular-pattern or trajectory enumeration. -/
theorem prefix_sharp {N K a : ℕ} (h : 485*a≤306*K) :
    PairCond N (N+K) a := by
  apply prefix_from_power (by omega)
  exact RiseSparse.Budget.pow_compare (p:=485) (q:=306)
    (by decide) (by decide +kernel) h

end CollatzConjecture.RiseSplit
#print axioms CollatzConjecture.RiseSplit.low_fall_excludes
#print axioms CollatzConjecture.RiseSplit.pair_of_split
#print axioms CollatzConjecture.RiseSplit.checks_sound
#print axioms CollatzConjecture.RiseSplit.checked_range
#print axioms CollatzConjecture.RiseSplit.prefix_sharp

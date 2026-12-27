import Collatz.Community.Ledger.PairedWalkDensity
import Collatz.Ledger.ShortcutBlockTransport
namespace CollatzConjecture.WalletPairMedian
open PairedWalk (State lo hi avg live fraction Holds)
noncomputable section
def dev (a:ℝ) (s:State):ℝ:=((s.1:ℝ)-a)^2
theorem drift (a:ℝ) (s:State) (positive:0<s.1) : dev a (lo s)+dev a (hi s)≤2*dev a s+2 :=by
  obtain ⟨k,c⟩:=s;cases k with
  | zero=>simp at positive
  | succ k=>
    by_cases h:c%2=0 <;> simp only [dev,lo,hi,h,ite_true,ite_false,Nat.succ_ne_zero,
      Nat.add_one_sub_one,Nat.cast_add,Nat.cast_one] <;> linarith
theorem stopped (a:ℝ) (d:ℕ) (s:State) :
    a^2*(1-avg d live s)≤dev a s+d :=by
  induction d generalizing s with
  | zero=>
    by_cases z:s=(0,0)
    · subst s;simp [avg,live,dev]
    · simp [avg,live,z,dev,sq_nonneg]
  | succ d ih=>
    by_cases zero:s.1=0
    · have low:0≤avg (d+1) live s:=(PairedWalk.avg_range _ _).1
      have pos:=mul_nonneg (sq_nonneg a) low
      simp only [dev,zero,Nat.cast_zero,zero_sub,neg_sq,Nat.cast_add,Nat.cast_one]
      linarith [show (0:ℝ)≤d by positivity]
    · have cap:=drift a s (Nat.pos_of_ne_zero zero)
      have hl:=ih (lo s)
      have hh:=ih (hi s)
      simp only [avg,Nat.cast_add,Nat.cast_one]
      linarith
theorem fraction_bound {s:State} {p q:WalletPairedWords.Arm} (rel:Holds s p q) (d:ℕ) :
    (s.1:ℝ)^2*fraction p q d≤d :=by
  have t:=stopped (s.1:ℝ) d s
  rw [PairedWalk.fraction,PairedWalk.exact_count rel]
  have h:(2:ℝ)^d≠0:=by positivity
  rw [mul_div_cancel_left₀ _ h]
  simpa [dev] using t
theorem half_time {s:State} {p q:WalletPairedWords.Arm} (rel:Holds s p q) (d:ℕ)
    (half:1/2≤fraction p q d) : s.1^2≤2*d :=by
  have m:=mul_le_mul_of_nonneg_left half (sq_nonneg (s.1:ℝ))
  have u:=fraction_bound rel d
  have h:(s.1:ℝ)^2≤2*d:=by linarith
  exact_mod_cast h
end
end CollatzConjecture.WalletPairMedian
namespace CollatzConjecture.WalletPairExponential
open PairedWalk (State lo hi avg live fraction Holds)
noncomputable section
def factor (r:ℝ) := (r+1/r)/2
theorem one_le {r:ℝ} (pos:0<r) : 1≤factor r :=by
  unfold factor
  field_simp
  nlinarith [sq_nonneg (r-1)]
theorem barrier {r:ℝ} (pos:0<r) (d:ℕ) (s:State) :
    (1-avg d live s)*r^s.1≤(factor r)^d :=by
  have b:=one_le pos
  induction d generalizing s with
  | zero=>
    by_cases z:s=(0,0)
    · subst s;simp [avg,live]
    · simp [avg,live,z]
  | succ d ih=>
    obtain ⟨k,c⟩:=s;cases k with
    | zero=>
      have h:0≤avg (d+1) live (0,c):=(PairedWalk.avg_range _ _).1
      have u:1≤factor r^(d+1):=one_le_pow₀ b
      simpa only [pow_zero,mul_one] using (show 1-avg (d+1) live (0,c)≤factor r^(d+1) by linarith)
    | succ k=>
      have L:=ih (lo (k+1,c));have H:=ih (hi (k+1,c))
      change (1-(avg d live (lo (k+1,c))+avg d live (hi (k+1,c)))/2)*r^(k+1)≤factor r^(d+1)
      rw [pow_succ (factor r)]
      by_cases ev:c%2=0
      · simp only [lo,hi,ev,ite_true] at *
        have bd:factor r^d≤factor r^d*factor r:=le_mul_of_one_le_right (by positivity) b
        linarith
      · have gl:(lo (k+1,c)).1=k+2:=by simp [lo,ev]
        have gh:(hi (k+1,c)).1=k:=by simp [hi,ev]
        rw [gl,pow_succ r (k+1)] at L
        rw [gh] at H
        have lp:(1-avg d live (lo (k+1,c)))*r^(k+1)≤factor r^d/r:=by
          apply (le_div_iff₀ pos).mpr
          simpa [mul_assoc] using L
        have hp:=(mul_le_mul_of_nonneg_right H pos.le)
        rw [mul_assoc,←pow_succ] at hp
        unfold factor at lp hp ⊢
        ring_nf at lp hp ⊢
        linarith
theorem fraction_exp {r:ℝ} (pos:0<r) {s:State} {p q:WalletPairedWords.Arm}
    (rel:Holds s p q) (d:ℕ) : fraction p q d*r^s.1≤factor r^d :=by
  rw [PairedWalk.fraction,PairedWalk.exact_count rel,mul_div_cancel_left₀ _ (show (2:ℝ)^d≠0 by positivity)]
  exact barrier pos d s
end
end CollatzConjecture.WalletPairExponential
namespace CollatzConjecture.WalletGainMedian
open WalletPairedWords (Arm val)
open PairedWalk (fraction Holds Win)
local notation "T" => shortcutStep
def donor (t:ℕ):ℕ:=170422476850+61917364224*t
def buyer (g t:ℕ):ℕ:=82+288*(5049+(2^15*3^(217+g))*t)
def low:Arm:=⟨3199029553,3^19,(by decide:Odd (3:ℕ)).pow⟩
def high (g:ℕ):Arm:=⟨337,3^(224+g),(by decide:Odd (3:ℕ)).pow⟩
theorem low20 (t:ℕ) : T^[20] (donor t)=val low t :=by
  unfold donor
  rw [show 61917364224=2^20*3^10 by decide, Nat.mul_assoc,shortcutIterate_add_pow]
  unfold val low
  change 3199029553+3^9*(3^10*t)=3199029553+3^19*t
  ring
theorem high20 (g t:ℕ) : T^[20] (buyer g t)=val (high g) t :=by
  unfold buyer
  rw [show 82+288*(5049+2^15*3^(217+g)*t)=1454194+2^20*(3^(219+g)*t) by
    rw [pow_add,pow_add];ring]
  rw [shortcutIterate_add_pow]
  unfold val high
  change 337+3^5*(3^(219+g)*t)=337+3^(224+g)*t
  rw [pow_add,pow_add];ring
theorem relation (g:ℕ):Holds (205+g,337-(3:ℤ)^(205+g)*3199029553) low (high g) :=by
  intro n
  simp only [val,low,high,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [show 224+g=(205+g)+19 by omega,pow_add]
  ring
theorem clock_iff (g d r:ℕ) : Win low (high g) d r ↔ ∀ n,
    T^[20+d] (donor (r+2^d*n))=T^[20+d] (buyer g (r+2^d*n)) :=by
  unfold Win
  simp only [show 20+d=d+20 by omega,Function.iterate_add_apply,low20,high20]
theorem half_time (g d:ℕ) (half:1/2≤fraction low (high g) d) : (205+g)^2≤2*d :=
  WalletPairMedian.half_time (relation g) d half
theorem exp_bound (g d:ℕ) {r:ℝ} (pos:0<r) :
    fraction low (high g) d*r^(205+g)≤WalletPairExponential.factor r^d :=
  WalletPairExponential.fraction_exp pos (relation g) d
end CollatzConjecture.WalletGainMedian
namespace CollatzConjecture.WalletCyclicRuns
def bad {M:ℕ} (A B:Finset (ZMod M)) (N:ℕ) : Finset (ZMod M) :=
  (Finset.range N).biUnion (fun i=>(A∪B).map (Equiv.addRight (-(i:ZMod M))).toEmbedding)
theorem card {M:ℕ} (A B:Finset (ZMod M)) (N:ℕ) :
    (bad A B N).card≤N*(A.card+B.card) :=by
  calc
    _≤_:=Finset.card_biUnion_le
    _=N*(A∪B).card:=by simp
    _≤_:=Nat.mul_le_mul_left _ (Finset.card_union_le A B)
theorem starts {M N:ℕ} [NeZero M] (A B:Finset (ZMod M))
    (room:N*(A.card+B.card)<M) :
    ∃ r:ZMod M,∀ i<N,r+(i:ZMod M)∉A ∧ r+(i:ZMod M)∉B :=by
  have c: (bad A B N).card < (Finset.univ:Finset (ZMod M)).card:=by
    simpa using (card A B N).trans_lt room
  obtain ⟨r,_,nr⟩:=Finset.exists_mem_notMem_of_card_lt_card c
  refine ⟨r,fun i hi=>?_⟩
  have notu:r+(i:ZMod M)∉A∪B:=by
    intro ha;apply nr
    apply Finset.mem_biUnion.mpr
    refine ⟨i,Finset.mem_range.mpr hi,Finset.mem_map.mpr ⟨r+i,ha,?_⟩⟩
    simp
  simpa [Finset.mem_union,not_or] using notu
end CollatzConjecture.WalletCyclicRuns
#print axioms CollatzConjecture.WalletGainMedian.exp_bound
#print axioms CollatzConjecture.WalletGainMedian.half_time
#print axioms CollatzConjecture.WalletCyclicRuns.starts

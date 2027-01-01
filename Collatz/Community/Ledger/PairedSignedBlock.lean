import Collatz.Community.Ledger.PairedHalfBlock
import Collatz.Community.Ledger.PairedSignedTable
import Collatz.Community.Ledger.PairedThreeOrbit
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-! Unconditional quantitative exclusions on common height lifts.
The smaller visitors here may follow either of two signed cycles.
The count uses 12 additional steps and needs no external table hypothesis. -/

namespace CollatzConjecture.SuffixThree
open PairedSuffix
open Function

theorem run_spec (j x : ℕ) :
    (run j x).1 = shortcutStep^[j] x ∧
    oddFactor j x = 3^(run j x).2 ∧ (run j x).2 ≤ j := by
  induction j generalizing x with
  | zero => simp [run, oddFactor]
  | succ j ih =>
    rw [run, oddFactor, iterate_succ_apply]
    by_cases h : x%2 = 0
    · rw [ite_eq_left h, ite_eq_left h, shortcutStep_of_mod_two_eq_zero h, mul_one]
      obtain ⟨a,b,c⟩ := ih (x/2)
      exact ⟨a, b, Nat.le_succ_of_le c⟩
    · rw [ite_eq_right h, ite_eq_right h, shortcutStep_of_mod_two_eq_one (by omega)]
      obtain ⟨a,b,c⟩ := ih ((3*x+1)/2)
      exact ⟨a, by rw [b]; exact (pow_succ _ _).symm, Nat.succ_le_succ c⟩

private theorem intercept12 {A a D : ℕ} (hd : D ≤ 136) (la : 4096 ≤ A)
    (hm : A%4096 = a) (u : ℕ × ℕ) (hu : run 12 (4096+a-D) = u) :
    4096*shortcutStep^[12] (A-D) + 3^u.2*(4096+a) = 3^u.2*A + 4096*u.1 := by
  have spec := run_spec 12 (4096+a-D)
  rw [hu] at spec
  let z := A/4096-1
  have rep : A = 4096*z+(4096+a) := by unfold z; omega
  have val : A-D = 2^12*z+(4096+a-D) := by omega
  rw [val, affine, spec.2.1, spec.1, rep]
  ring

private theorem balanceMod {x y u v a b : ℕ}
    (h : 4096*x + v*(4096+b) = 4096*y + u*(4096+a)) :
    u*a ≡ v*b [MOD 4096] := by
  rw [mul_add, mul_add] at h
  unfold Nat.ModEq
  omega

private theorem large12 {e U : ℕ} (he : 40 ≤ e) (hu : 0 < U) :
    4096 ≤ 3^e*U :=
  (show 4096 ≤ (3:ℕ)^12 by decide).trans
    ((Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (by omega : 12 ≤ e)).trans
      (Nat.le_mul_of_pos_right _ hu))

private theorem balancedMeet {D p a b A U e : ℕ}
    (ha : a<4096) (hb : b<4096) (hd : D ≤ 136) (hp : p ≤ 136)
    (hu : 0 < U) (he : 52 ≤ e) (Aeq : A=3^e*U) (amod : A%4096=a)
    (u v : ℕ × ℕ) (ur : run 12 (4096+a-D) = u) (vr : run 12 (4096+b-p) = v)
    (bal : 4096*u.1 + 3^v.2*(4096+b) = 4096*v.1 + 3^u.2*(4096+a)) :
    ∃ E : ℕ, 40 ≤ E ∧ E ≤ e+12 ∧
      shortcutStep^[12] (A-D) = shortcutStep^[12] (3^E*U-p) := by
  have ul := (run_spec 12 (4096+a-D)).2.2
  have vl := (run_spec 12 (4096+b-p)).2.2
  rw [ur] at ul
  rw [vr] at vl
  let E := e+u.2-v.2
  have lo : 40 ≤ E := by unfold E; omega
  refine ⟨E, lo, by unfold E; omega, ?_⟩
  have lead : 3^u.2*A = 3^v.2*(3^E*U) := by
    rw [Aeq, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
      show u.2+e = v.2+E by unfold E; omega]
  have ra : A ≡ a [MOD 4096] := amod.trans (Nat.mod_eq_of_lt ha).symm
  have rb : 3^E*U ≡ b [MOD 4096] := by
    have co : Nat.Coprime 4096 (3^v.2) := Nat.Coprime.pow_right _ (by decide)
    apply Nat.ModEq.cancel_left_of_coprime co
    rw [← lead]
    exact (ra.mul_left _).trans (balanceMod bal)
  have la : 4096 ≤ A := by rw [Aeq]; exact large12 (by omega) hu
  have bm : 3^E*U%4096 = b := Eq.trans rb (Nat.mod_eq_of_lt hb)
  have first := intercept12 hd la amod u ur
  have second := intercept12 hp (large12 lo hu) bm v vr
  rw [lead] at first
  omega

theorem meet12 {s i a w A U e : ℕ} (ha : a<4096) (hd : PairedSuffix.d i ≤ 136)
    (hu : 0 < U) (he : 52 ≤ e) (Aeq : A=3^e*U) (amod : A%4096=a)
    (ok : valid s (i*4096+a) w=true) :
    ∃ E p : ℕ, 40 ≤ E ∧ E ≤ e+12 ∧ (p=1 ∨ p=5 ∨ p=7 ∨ p=10) ∧
      shortcutStep^[12] (A-PairedSuffix.d i)=shortcutStep^[12] (3^E*U-p) := by
  have idx : (i*4096+a)/4096 = i := by omega
  have res : (i*4096+a)%4096 = a := by omega
  simp only [valid, idx, res, Bool.and_eq_true, beq_iff_eq] at ok
  let p := base (w/4096)
  have hp : p=1 ∨ p=5 ∨ p=7 ∨ p=10 := by
    unfold p base
    split
    · omega
    split
    · omega
    split <;> omega
  have hb : w%4096 < 4096 := Nat.mod_lt _ (by decide)
  obtain ⟨E, lo, hi, eq⟩ := balancedMeet ha hb hd (show p ≤ 136 by omega)
    hu he Aeq amod _ _ rfl rfl ok.2
  exact ⟨E, p, lo, hi, hp, eq⟩

end CollatzConjecture.SuffixThree

namespace CollatzConjecture.SuffixThree
open Finset PairedSuffix

/-- Choosing one height shift for each valid key preserves the count, because
    the shift determines both components of the key. -/
theorem phase_keys {H U : ℕ} (po : U%2=1)
    (ok : ∃ t : Finset ℕ, t.card=1206 ∧ ∀ key ∈ t, ∃ w, valid (3^H*U%8) key w=true) :
    ∃ t : Finset ℕ, t ⊆ range 5632 ∧ t.card=1206 ∧ ∀ j ∈ t,
      ∃ l i a w : ℕ, i<11 ∧ a<4096 ∧ H+1062882*j=11*l+i ∧
        (3^(7*l+k i+1)*U)%4096=a ∧ valid (3^H*U%8) (i*4096+a) w=true := by
  obtain ⟨t, ht, good⟩ := ok
  let code (j : ℕ) :=
    let i := (H+1062882*j)%11
    let l := (H+1062882*j)/11
    i*4096+(3^(7*l+k i+1)*U)%4096
  have pick (key : ↥t) : ∃ j, j<5632 ∧ code j = key.val := by
    obtain ⟨w, hw⟩ := good key.val key.property
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.mod_mul_mod] at hw
    obtain ⟨j, l, hj, hl, ha⟩ := choose_phase hw.1.1 (Nat.mod_lt _ (by decide : 0 < 4096))
      hw.1.2 po
    refine ⟨j, hj, ?_⟩
    have hi := hw.1.1
    dsimp only [code]
    rw [show (H+1062882*j)%11 = key.val/4096 by omega,
        show (H+1062882*j)/11 = l by omega, ha]
    omega
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice pick
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext ((hf x).2.symm.trans ((congrArg code h).trans (hf y).2))
  refine ⟨t.attach.image f, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨x, _, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (hf x).1
  · rw [card_image_of_injective _ inj, card_attach, ht]
  · intro j hj
    obtain ⟨x, _, rfl⟩ := mem_image.mp hj
    obtain ⟨w, hw⟩ := good x.val x.property
    rw [← (hf x).2] at hw
    let l := (H+1062882*f x)/11
    let i := (H+1062882*f x)%11
    exact ⟨l, i, (3^(7*l+k i+1)*U)%4096, w, by unfold i; omega, by omega,
      by unfold i l; omega, rfl, hw⟩

end CollatzConjecture.SuffixThree

namespace CollatzConjecture.SuffixThree
open Finset PairedInitialClocks PairedCollisionPrefixes PairedHalf OneFamilyComponentMinimum PairedSuffix

def Side (arm : ℕ → ℕ) (h : ℕ) : Prop :=
  ∃ W q, 3^17 ≤ W ∧ W < 2*3^17 ∧ 2^h*W = 3603366 + 3^17*q ∧
    Tested q ∧ ¬ ComponentMin (arm q)

theorem either_side {h : ℕ} (hit : Side t h ∨ Side m h) : Exclusion false h := by
  rcases hit with ⟨W,q,lo,hi,eq,test,ex⟩ | ⟨W,q,lo,hi,eq,test,ex⟩
  · exact ⟨W,q,lo,hi,eq,test,Or.inl ex⟩
  · exact ⟨W,q,lo,hi,eq,test,Or.inr ex⟩

/-- At a fixed height the admissible interval for W spans one residue period.
Cancelling the power of two identifies the two witnesses. -/
theorem both_sides {h : ℕ} (hit : Side t h ∧ Side m h) : Exclusion true h := by
  obtain ⟨⟨W,q,lo,hi,eq,test,ex⟩,⟨V,p,lo',hi',eq',_,ex'⟩⟩ := hit
  have co : Nat.Coprime (3^17) (2^h) := Nat.Coprime.pow_right h (by decide)
  have same : W ≡ V [MOD 3^17] := by
    apply Nat.ModEq.cancel_left_of_coprime co
    rw [eq, eq', Nat.add_modulus_mul_modEq_iff, Nat.modEq_add_modulus_mul_iff]
  obtain rfl : W = V := same.eq_of_abs_lt (by rw [abs_lt]; constructor <;> omega)
  obtain rfl : q = p := by omega
  exact ⟨W,q,lo,hi,eq,test,And.intro ex ex'⟩

/-- Count the two exclusion predicates over 256 consecutive blocks.
The row labels can be chosen afresh at the start of each block. -/
theorem strong_count
    (left : ∀ h n, 16384 ≤ h → Label h n → (n%12 = 5 ∨ n%12 = 7) →
      ∀ j, Side t (h + 1062882*j))
    (right : ∀ h n, 16384 ≤ h → Label h n →
      ∃ s : Finset ℕ, s ⊆ range 5632 ∧ s.card = 1206 ∧ ∀ j ∈ s, Side m (h + 1062882*j))
    (N : ℕ) (large : 16384 ≤ N) :
    (∃ s : Finset ℕ, s ⊆ range 1532454764544 ∧ s.card = 930302350848 ∧
      ∀ r ∈ s, Exclusion false (N+r)) ∧
    (∃ s : Finset ℕ, s ⊆ range 1532454764544 ∧ s.card = 164074968576 ∧
      ∀ r ∈ s, Exclusion true (N+r)) := by
  have small (L : ℕ) (hl : N ≤ L) :
      (∃ s : Finset ℕ, s ⊆ range 5986151424 ∧ s.card = 531441 * (5632 + 1206) ∧
        ∀ r ∈ s, Side t (L+r) ∨ Side m (L+r)) ∧
      (∃ s : Finset ℕ, s ⊆ range 5986151424 ∧ s.card = 531441 * 1206 ∧
        ∀ r ∈ s, Side t (L+r) ∧ Side m (L+r)) := by
    have labels (r : ℕ) : ∃ n, Label (L+r) n := by
      obtain ⟨W,q,lo,hi,eq,_⟩ := lift_exists (L+r)
      exact get_label (q := q) lo hi eq
    obtain ⟨f,hf⟩ := Classical.axiomOfChoice labels
    apply blocks (fun r => Side t (L+r)) (fun r => Side m (L+r))
      _ (filter_subset _ _) (count_labels L f hf)
    · intro r hr j _
      rw [← Nat.add_assoc]
      exact left (L+r) (f r) (by omega) (hf r) (mem_filter.mp hr).2 j
    · intro r _
      obtain ⟨s,sub,card,hit⟩ := right (L+r) (f r) (by omega) (hf r)
      exact ⟨s,sub,card,fun j hj => by rw [← Nat.add_assoc]; exact hit j hj⟩
  constructor
  · apply repeat256 (Exclusion false) (531441 * (5632 + 1206)) N
    intro L hl
    obtain ⟨s,sub,card,hit⟩ := (small L hl).1
    exact ⟨s,sub,card,fun r hr => either_side (hit r hr)⟩
  · apply repeat256 (Exclusion true) (531441 * 1206) N
    intro L hl
    obtain ⟨s,sub,card,hit⟩ := (small L hl).2
    exact ⟨s,sub,card,fun r hr => both_sides (hit r hr)⟩

end CollatzConjecture.SuffixThree

namespace CollatzConjecture.SuffixThree
open Finset Function PairedInitialClocks PairedCollisionPrefixes PairedHalf
open OneFamilyComponentMinimum PairedSuffix PairedHeightOrder

private theorem more_periods {H n q : ℕ} (j : ℕ)
    (eq : 2^H*n = 44486+3^13*q) :
    ∃ Q : ℕ, 2^(H+1062882*j)*n = 44486+3^13*Q := by
  have step : 2^(1062882*j) ≡ 1 [MOD 3^13] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one, ← orderOf_dvd_iff_pow_eq_one,order_two]
    exact dvd_mul_right _ _
  have all : 2^(H+1062882*j)*n ≡ 44486 [MOD 3^13] := by
    rw [pow_add,mul_comm (2^H),mul_assoc,eq]
    refine (step.mul_right _).trans ?_
    rw [one_mul, Nat.add_modulus_mul_modEq_iff]
  refine ⟨(2^(H+1062882*j)*n)/3^13,?_⟩
  have val := Nat.mod_add_div (2^(H+1062882*j)*n) (3^13)
  rw [show 2^(H+1062882*j)*n%3^13 = 44486 from all] at val
  exact val.symm

theorem left_row (h n : ℕ) (large : 16384 ≤ h) (lab : Label h n)
    (good : n%12=5 ∨ n%12=7) (j : ℕ) : Side t (h+1062882*j) := by
  obtain ⟨hnOdd,nt,bn,W,q,v,lo,hi,_,wn,eq⟩ := lab
  obtain ⟨Q,ev⟩ := more_periods j eq
  rw [Nat.add_right_comm h v] at ev
  have id : 2^(h+1062882*j)*W=3603366+3^17*Q := by
    rw [wn, ← mul_assoc, ← pow_add, mul_left_comm,ev]
    ring
  have again : Label (h+1062882*j) n := ⟨hnOdd,nt,bn,W,Q,v,lo,hi,id,wn,ev⟩
  obtain ⟨W',q',_,low,up,eq',pair,ex,_⟩ :=
    hit_of_label (by omega : 16384 ≤ h+1062882*j) again good
  exact ⟨W',q',low,up,eq',pair,ex⟩

/-- A validated residue supplies a strictly smaller positive visitor
for the actual m orbit. The height margin applies to all four offsets. -/
theorem signed_right {H n l i a w s q : ℕ} (big : 16384 ≤ H) (pn : 0 < n)
    (eq : 2^H*n=44486+3^13*q) (hi : i<11) (ha : a<4096) (align : H=11*l+i)
    (amod : (3^(7*l+k i+1)*(81*n))%4096=a) (ok : valid s (i*4096+a) w=true) :
    ∃ y j : ℕ, 0 < y ∧ y < t q ∧ shortcutStep^[12+(H+11)] (m q)=shortcutStep^[j] y := by
  obtain ⟨_,hd,hk⟩ := phase_bounds hi
  have pos : 0<81*n := by omega
  have st : shortcutStep^[11] (m q)+41 = 3*2^(11*l+i)*(81*n) := by
    rw [start_m,← align,mul_assoc,mul_left_comm (2^H),eq]
    unfold X
    ring
  have first := phase hi pos st
  rw [← align] at first
  obtain ⟨E,p,lower,upper,offset,meet⟩ :=
    meet12 ha hd pos (by omega : 52≤7*l+k i+1) rfl amod ok
  have lim : 2^H*(81*n) < 16*t q := by
    rw [mul_left_comm,eq]
    unfold t
    omega
  obtain ⟨y,j,py,byT,yt⟩ := tiny big lower (by omega) pos lim offset
  rw [← first,← yt,Nat.add_sub_cancel,Nat.add_sub_cancel] at meet
  refine ⟨y,12+j,py,byT,?_⟩
  rw [iterate_add_apply,iterate_add_apply,iterate_add_apply]
  exact meet

/-- Each label has at least 1206 different shifts at which the second
source fails the component-minimum condition. -/
theorem right_row (h n : ℕ) (large : 16384 ≤ h) (lab : Label h n) :
    ∃ z : Finset ℕ, z ⊆ range 5632 ∧ z.card=1206 ∧ ∀ j ∈ z, Side m (h+1062882*j) := by
  obtain ⟨hnOdd,_,_,W,q,v,lo,hi,_,wn,eq⟩ := lab
  have odd : (81*n)%2=1 := by omega
  have odd3 : 3^(h+v) ≡ 1 [MOD 2] := by
    simpa only [one_pow] using (show (3:ℕ) ≡ 1 [MOD 2] by decide).pow (h+v)
  have odd8 : (3^(h+v)*(81*n)%8)%2=1 := by
    have red := odd3.mul_right (81*n)
    rw [one_mul] at red
    unfold Nat.ModEq at red
    omega
  obtain ⟨z,sub,ct,keys⟩ := phase_keys (H:=h+v) odd (table (by omega) odd8)
  refine ⟨z,sub,ct,?_⟩
  intro j hj
  obtain ⟨l,i,a,w,bi,ba,align,res,ok⟩ := keys j hj
  obtain ⟨Q,ev⟩ := more_periods j eq
  rw [Nat.add_right_comm h v] at ev align
  have id : 2^(h+1062882*j)*W=3603366+3^17*Q := by
    rw [wn, ← mul_assoc, ← pow_add, mul_left_comm,ev]
    ring
  obtain ⟨y,b,py,ty,meet⟩ :=
    signed_right (by omega) (by omega) ev bi ba align res ok
  have test := tested (by omega : 16384 ≤ h+1062882*j) lo hi id
  refine ⟨W,Q,lo,hi,id,test,?_⟩
  exact fun least => (least y py ⟨_,b,meet⟩).not_gt (ty.trans test.order)

/-- No finite counting hypotheses. In each indicated block, one of the
two minima fails at least 930302350848 times, and both minima fail
on the same input at least 164074968576 times. -/
theorem signed_block (N : ℕ) (large : 16384 ≤ N) :
    (∃ z : Finset ℕ, z ⊆ range 1532454764544 ∧ z.card=930302350848 ∧
      ∀ r ∈ z, Exclusion false (N+r)) ∧
    (∃ z : Finset ℕ, z ⊆ range 1532454764544 ∧ z.card=164074968576 ∧
      ∀ r ∈ z, Exclusion true (N+r)) :=
  strong_count left_row right_row N large

/-- The original two thresholds follow by thinning the two witness sets. -/
theorem requested_block (N : ℕ) (large : 16384 ≤ N) :
    (∃ z : Finset ℕ, z ⊆ range 1532454764544 ∧ z.card=926797152513 ∧
      ∀ r ∈ z, Exclusion false (N+r)) ∧
    (∃ z : Finset ℕ, z ⊆ range 1532454764544 ∧ z.card=103685526820 ∧
      ∀ r ∈ z, Exclusion true (N+r)) := by
  obtain ⟨⟨a,sa,ca,wa⟩,⟨b,sb,cb,wb⟩⟩ := signed_block N large
  obtain ⟨u,su,cu⟩ := Finset.exists_subset_card_eq (show 926797152513 ≤ a.card by omega)
  obtain ⟨v,sv,cv⟩ := Finset.exists_subset_card_eq (show 103685526820 ≤ b.card by omega)
  exact ⟨⟨u,fun _ h => sa (su h),cu,fun r h => wa r (su h)⟩,
    ⟨v,fun _ h => sb (sv h),cv,fun r h => wb r (sv h)⟩⟩

#print axioms requested_block
#print axioms meet12
#print axioms phase_keys
#print axioms signed_right
#print axioms right_row
#print axioms signed_block
end CollatzConjecture.SuffixThree

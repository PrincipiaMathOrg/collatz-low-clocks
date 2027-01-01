import Collatz.Community.Ledger.WalletUnitDonorRank
namespace CollatzConjecture.WalletUnitDonorStrict
open WalletScaledReceipts (Ticket book Test Caller valid)
open WalletUnifiedResidual (V Residual)
open WalletUnitDonorArithmetic (Q)
local notation "T" => shortcutStep

def ray (n t : ℕ) :=379+9*2^n*t

private theorem opposite (m : ℕ) (late : 56 ≤ m) : T^[m] 24256%2≠T^[m] 218303%2 :=by
  have flip (j : ℕ) : T^[j] 2%2≠T^[j] 1%2 :=by
    induction j with
    | zero=>decide
    | succ j ih=>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,
        show T 1=2 by decide,show T 2=1 by decide];exact ih.symm
  rw [show m=m-56+56 by omega]
  simp only [Function.iterate_add_apply,
    show T^[56] 24256=2 by decide +kernel,show T^[56] 218303=1 by decide +kernel]
  exact flip _

private theorem bit (a u m : ℕ) : T^[m] (a+2^m*(2*u))%2=T^[m] a%2 :=by
  rw [shortcutIterate_add_pow,show shortcutSlope m a*(2*u)=2*(shortcutSlope m a*u) by ring]
  simp

theorem miss (m n t : ℕ) (late : 56 ≤ m) (fit : m ≤ n+5) :
    T^[m] (64*ray n t)≠T^[m] (9*(64*ray n t)-1) :=by
  let w:=n+5-m
  have eq : 2^m*2^w=2^n*32 :=by
    rw [←pow_add,show m+w=n+5 by dsimp only [w];omega,pow_add];norm_num
  have l : 64*ray n t=24256+2^m*(2*(9*2^w*t)) :=by unfold ray;nlinarith [congrArg (fun x : ℕ=>18*t*x) eq]
  have r : 9*(64*ray n t)-1=218303+2^m*(2*(81*2^w*t)) :=by
    rw [l,Nat.mul_add,show 9*(2^m*(2*(9*2^w*t)))=2^m*(2*(81*2^w*t)) by ring];omega
  intro same
  have hc:=congrArg (fun x : ℕ=>x%2) same
  change T^[m] (64*ray n t)%2=T^[m] (9*(64*ray n t)-1)%2 at hc
  rw [r,l,bit,bit] at hc;exact opposite m late hc

private theorem bits (n t : ℕ) (deep : 11≤n) : ∃ v,ray n t=379+18432*v :=by
  obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le deep
  refine ⟨2^v*t,?_⟩
  unfold ray;rw [pow_add];ring

private theorem no_ticket {x : ℕ} (shape : ∃ v,x=379+18432*v) {r : Ticket} (mem : r∈book) :
    ∀ t,x≠WalletScaledReceipts.B r t :=by
  obtain ⟨v,rfl⟩:=shape
  simp only [WalletScaledReceipts.book,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> intro t <;>
    simp only [WalletScaledReceipts.B,WalletScaledReceipts.r0,WalletScaledReceipts.r1,WalletScaledReceipts.r2] <;> omega

theorem previous (J : ℕ→ℕ) (n t : ℕ) (deep : 11≤n) (late : 56≤J (ray n t))
    (fit : J (ray n t)≤n+5) : Residual J (ray n t) :=by
  let x:=ray n t
  have shape:=bits n t deep
  have none : (book.any (fun r=>Test r (64*x)))=false :=by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨r,mem,yes⟩:=List.any_eq_true.mp hit
    obtain ⟨u,eq⟩:=WalletScaledReceipts.hit (valid mem) yes
    apply no_ticket shape mem u
    change 64*x=64*WalletScaledReceipts.B r u at eq
    omega
  have out : WalletUniformScale.ticket x=false :=by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨r,mem,yes⟩:=List.any_eq_true.mp hit
    obtain ⟨u,eq⟩:=WalletScaledReceipts.owner (valid mem) yes
    exact no_ticket shape mem u eq
  have test : WalletFifteenGap.check (J x) (64*x) (9*(64*x)-1)=false :=by
    exact decide_eq_false (miss (J x) n t late fit)
  have first : WalletUniformScale.accepts J x=false :=by
    simp [WalletUniformScale.accepts,WalletUniformScale.mark,
      show 64*x/64=x by omega,test,none]
  obtain ⟨u,eq⟩:=shape
  refine ⟨by omega,by omega,Or.inr (Or.inl (by omega)),first,out,?_,?_⟩
  · intro h _;dsimp [WalletNativeAffordable.b,WalletFifteenGap.B];omega
  · intro v;unfold WalletLiteralReciprocal.b;omega

theorem exact_improvement : ∃ M,M=1055 ∧ 64≤M ∧ 379<2^M ∧
    (∀ J (P : ℕ→Prop),(∀ n,P n↔P (T n)) →
      ((∀ x,0<x → x%9=1 → Q P x) ↔
        ∀ x,Residual J x → x%2^M≠379 → TriplingAgreementBelowWith (V J) P x → Q P x)) ∧
    ∀ n,M≤n → Residual Nat.log2 (ray n 1) ∧ ray n 1%2^M=379 :=by
  obtain ⟨M,form,big,small,fund⟩:=WalletUnitDonorRank.local_exact (b:=379) (h:=39) (k:=88)
    (by decide) (by decide +kernel) (by decide +kernel) 64
  have digit : WalletUnitDonorCone.depthOf 379 39 88 WalletUnitDonorRank.C 64=1055 :=by decide +kernel
  refine ⟨M,form.trans digit,big,small,?_,?_⟩
  · intro J P inv
    change (∀ x,0<x → x%9=1 → WalletFiveEqualRank.Q P x) ↔ _
    rw [WalletUnifiedResidual.criterion J inv]
    constructor
    · intro all x r _;exact all x r
    · intro cb x r below
      by_cases addr : x%2^M=379
      · exact fund J x addr inv below
      · exact cb x r addr below
  · intro n deep
    have pos : 0<ray n 1 :=by unfold ray;positivity
    have lower : n≤(ray n 1).log2 :=by
      apply (Nat.le_log2 pos.ne').mpr
      unfold ray;omega
    have upper : (ray n 1).log2<n+5 :=by
      apply (Nat.log2_lt pos.ne').mpr
      have high : 379<2^n :=small.trans_le (Nat.pow_le_pow_right (by decide) deep)
      unfold ray;rw [pow_add];omega
    refine ⟨previous _ _ _ (by omega) (by omega) (by omega),?_⟩
    obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le deep
    unfold ray;rw [pow_add]
    rw [show 379+9*(2^M*2^v)*1=379+2^M*(9*2^v) by ring,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt small

theorem improvement : ∃ M,64≤M ∧ 379<2^M ∧
    (∀ J (P : ℕ→Prop),(∀ n,P n↔P (T n)) →
      ((∀ x,0<x → x%9=1 → Q P x) ↔
        ∀ x,Residual J x → x%2^M≠379 → TriplingAgreementBelowWith (V J) P x → Q P x)) ∧
    ∀ n,M≤n → Residual Nat.log2 (ray n 1) ∧ ray n 1%2^M=379 :=by
  obtain ⟨M,_,shape⟩:=exact_improvement
  exact ⟨M,shape⟩

#print axioms exact_improvement
#print axioms previous
#print axioms improvement
end CollatzConjecture.WalletUnitDonorStrict

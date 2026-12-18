import Collatz.Community.Ledger.WalletBinaryScalar
namespace CollatzConjecture.WalletTopBitEscape
open WalletPairedWords (Arm val)
open PairedWalk (State Holds Win lo hi)
open WalletMergerEnvelopes (Reach)
local notation "T" => shortcutStep

def Safe (s:State) := s≠(0,0) ∧ s≠(1,1)
theorem safe_child {s:State} (nz:s≠(0,0)) : Safe (lo s) ∨ Safe (hi s) :=by
  obtain ⟨k,c⟩:=s
  rcases k with _|k
  · left
    simp at nz
    by_cases e:c%2=0 <;> simp [Safe,lo,e] <;> omega
  · rcases k with _|k
    · by_cases e:c%2=0
      · by_cases is:c=2
        · subst c;right;unfold Safe;decide +kernel
        · left;simp [Safe,lo,e] <;> omega
      · left;simp [Safe,lo,e]
    · left;by_cases e:c%2=0 <;> simp [Safe,lo,e]

theorem safe_keeps {s:State} (ok:Safe s) : ¬Reach 1 s :=by
  obtain ⟨k,c⟩:=s
  rcases k with _|k
  · simp [Safe] at ok
    by_cases e:c%2=0 <;> simp [Reach,lo,hi,e] <;> omega
  · rcases k with _|k
    · simp [Safe] at ok
      by_cases e:c%2=0 <;> simp [Reach,lo,hi,e] <;> omega
    · by_cases e:c%2=0 <;> simp [Reach,lo,hi,e]

theorem sym {p q:Arm} {d r:ℕ} (hit:Win p q d r) : Win q p d r:=fun n=>(hit n).symm

theorem finish {p q:Arm} {s:State} (rel:Holds s p q) (live:s≠(0,0)) :
    ∃ i<2,¬Win p q 2 (i+2) :=by
  rcases safe_child live with L|R
  · obtain ⟨i,lt,ev⟩:=WalletPairedWords.choose p 0 (by decide)
    refine ⟨i,lt,fun h=>?_⟩
    have win:Win (WalletPairedWords.next p i) (WalletPairedWords.next q i) 1 1:=(PairedWalk.next_win p q 1 i 1).mp h
    exact safe_keeps L (WalletMergerEnvelopes.realize_word (by decide) (PairedWalk.move_lo rel ev) win)
  · obtain ⟨i,lt,od⟩:=WalletPairedWords.choose p 1 (by decide)
    refine ⟨i,lt,fun h=>?_⟩
    have win:Win (WalletPairedWords.next p i) (WalletPairedWords.next q i) 1 1:=(PairedWalk.next_win p q 1 i 1).mp h
    rcases PairedWalk.move_hi rel od with a|a
    · exact safe_keeps R (WalletMergerEnvelopes.realize_word (by decide) a win)
    · exact safe_keeps R (WalletMergerEnvelopes.realize_word (by decide) a (sym win))

def Oriented (p q:Arm) := ∃ s,Holds s p q ∨ Holds s q p
theorem turn {p q:Arm} (h:Oriented p q) : Oriented q p:=by obtain ⟨s,h⟩:=h;exact ⟨s,h.symm⟩
theorem next_dir {s:State} {p q:Arm} (rel:Holds s p q) (i:ℕ):
    Oriented (WalletPairedWords.next p i) (WalletPairedWords.next q i) :=by
  by_cases ev:val p i%2=0
  · exact ⟨lo s,Or.inl (PairedWalk.move_lo rel ev)⟩
  · exact ⟨hi s,PairedWalk.move_hi rel (by omega)⟩
theorem advance {p q:Arm} (h:Oriented p q) (i:ℕ) : Oriented (WalletPairedWords.next p i) (WalletPairedWords.next q i) :=by
  obtain ⟨s,h|h⟩:=h
  · exact next_dir h i
  · exact turn (next_dir h i)

theorem top_bit {p q:Arm} {d r:ℕ} (h:Oriented p q) (small:r<2^d) (bad:¬Win p q d r) :
    ∃ i<2, ¬Win p q (d+2) (r+2^d*(i+2)) :=by
  induction d generalizing r p q with
  | zero =>
    have eq:r=0:=by rw [pow_zero] at small;omega
    subst r
    have n:(¬∀ x,val p x=val q x):=by simpa [Win] using bad
    obtain ⟨s,rel|rel⟩:=h
    · simpa using finish rel (fun z=>n ((PairedWalk.same_iff rel).mpr z))
    · have live:s≠(0,0):=fun z=>n (fun x=>((PairedWalk.same_iff rel).mpr z x).symm)
      obtain ⟨i,lt,fail⟩:=finish rel live
      exact ⟨i,lt,by simpa using fun w=>fail (sym w)⟩
  | succ d ih =>
    let b:=r%2
    let t:=r/2
    have eq:r=b+2*t:=by dsimp [b,t];omega
    have ht:t<2^d:=by rw [pow_succ] at small;dsimp [t];omega
    have no:¬Win (WalletPairedWords.next p b) (WalletPairedWords.next q b) d t:=by
      intro w;apply bad;rw [eq];exact (PairedWalk.next_win p q d b t).mpr w
    obtain ⟨i,lt,fail⟩:=ih (advance h b) ht no
    refine ⟨i,lt,fun hit=>fail ((PairedWalk.next_win p q (d+2) b _).mp ?_)⟩
    convert hit using 1
    rw [eq,pow_succ];ring
#print axioms top_bit
end CollatzConjecture.WalletTopBitEscape

namespace CollatzConjecture.WalletPhysicalWordCounts
open PairedWalk (Win Holds)
open WalletPairedWords (Arm val)
local notation "T" => shortcutStep
noncomputable section
open scoped Classical
def missed (p q:Arm) (d:ℕ) := (Finset.range (2^d)).filter (fun i=>¬Win p q d i)
def physical (p q:Arm) (d a:ℕ) := (Finset.range (2^d)).filter (fun i=>T^[d] (val p (a+i))≠T^[d] (val q (a+i)))

def offset (a N w:ℕ) := if a%N≤w then w-a%N else N+w-a%N
theorem locate {w N:ℕ} (a:ℕ) (lt:w<N) :
    offset a N w<N ∧ (a+offset a N w)%N=w ∧ w≤a+offset a N w :=by
  have pos:0<N:=by omega
  have eq:=Nat.mod_add_div a N
  have L:=Nat.mod_lt a pos
  unfold offset
  split <;> rename_i b
  · have carry:a+(w-a%N)=w+N*(a/N):=by omega
    rw [carry,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
    constructor <;> omega
  · have carry:a+(N+w-a%N)=w+N*(a/N+1):=by rw [Nat.mul_add,Nat.mul_one];omega
    rw [carry,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
    constructor <;> omega

theorem upper (p q:Arm) (d a:ℕ) : (physical p q d a).card≤(missed p q d).card :=by
  apply Finset.card_le_card_of_injOn (fun i=>(a+i)%2^d)
  · intro i hi
    obtain ⟨_,no⟩:=Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
    intro hit;apply no
    simpa only [Nat.mod_add_div] using hit ((a+i)/2^d)
  · intro i hi j hj eq
    have x:=Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have y:=Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    change (a+i)%2^d=(a+j)%2^d at eq
    have orig: i≡j [MOD 2^d]:=Nat.ModEq.add_left_cancel' a eq
    change i%2^d=j%2^d at orig
    rwa [Nat.mod_eq_of_lt x,Nat.mod_eq_of_lt y] at orig

theorem lower {p q:Arm} {k:ℕ} {c:ℤ} (rel:Holds (k,c) p q) (d a:ℕ)
    (threshold:18*c.natAbs<5*3^k*2^(d+2)) :
    (missed p q d).card≤(physical p q (d+2) a).card :=by
  let M:ℕ:=2^d
  let N:ℕ:=2^(d+2)
  have four:N=4*M:=by dsimp [N,M];rw [pow_add];ring
  have orient:WalletTopBitEscape.Oriented p q:=⟨_,Or.inl rel⟩
  have pick (r:ℕ):∃ i,r∈missed p q d → i<2 ∧ ¬Win p q (d+2) (r+M*(i+2)):=by
    by_cases hr:r∈missed p q d
    · obtain ⟨small,fail⟩:=Finset.mem_filter.mp hr
      obtain ⟨i,lt,win⟩:=WalletTopBitEscape.top_bit orient (Finset.mem_range.mp small) fail
      exact ⟨i,fun _=>⟨lt,win⟩⟩
    · exact ⟨0,fun h=>False.elim (hr h)⟩
  choose i choose_i using pick
  let w (r:ℕ):=r+M*(i r+2)
  have bounds (r:ℕ) (h:r∈missed p q d): 2*M≤w r ∧ w r<N :=by
    have small:r<M:=Finset.mem_range.mp (Finset.mem_filter.mp h).1
    have lt: i r<2:=(choose_i r h).1
    dsimp [w];rw [four];rcases (show i r=0 ∨ i r=1 by omega) with e|e <;> rw [e] <;> omega
  apply Finset.card_le_card_of_injOn (fun r=>offset a N (w r))
  · intro r hr
    obtain ⟨high,cap⟩:=bounds r hr
    obtain ⟨lt,z,large⟩:=locate a cap
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,?_⟩
    intro hit
    have op:0<p.slope:=by obtain ⟨j,hj⟩:=p.odd;omega
    have ge:2*M≤val p (a+offset a N (w r)):=
      (high.trans large).trans ((Nat.le_mul_of_pos_left _ op).trans (Nat.le_add_left ..))
    have paid:3^k*2^(d+2)+18*c.natAbs<12*3^k*val p (a+offset a N (w r)):=by
      have mul:=Nat.mul_le_mul_left (12*3^k) ge
      change 18*c.natAbs<5*3^k*N at threshold
      change 3^k*N+_ < _
      rw [four] at threshold mul ⊢;linarith only [threshold,mul]
    have win:=WalletBinaryScalar.binary_word rel paid hit
    change (a+offset a N (w r))%2^(d+2)=w r at z
    rw [z] at win
    exact (choose_i r hr).2 win
  · intro r hr t ht eq
    have r0:=locate a (bounds r hr).2
    have t0:=locate a (bounds t ht).2
    have wEq:w r=w t:=r0.2.1.symm.trans ((congrArg (fun x=>(a+x)%N) eq).trans t0.2.1)
    have low (j:ℕ) (hj:j∈missed p q d):w j%M=j:=by
      dsimp [w];rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)]
    exact (low r hr).symm.trans ((congrArg (·%M) wEq).trans (low t ht))
theorem exact_far {p q:Arm} {k:ℕ} {c:ℤ} (rel:Holds (k,c) p q) (d a:ℕ)
    (large:3^k*2^d+18*c.natAbs<12*3^k*val p a) :
    (physical p q d a).card=(missed p q d).card :=by
  apply Nat.le_antisymm (upper ..)
  let N:ℕ:=2^d
  apply Finset.card_le_card_of_injOn (offset a N)
  · intro r hr
    obtain ⟨rb,miss⟩:=Finset.mem_filter.mp hr
    have z:=locate a (Finset.mem_range.mp rb)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr z.1,?_⟩
    intro scalar
    have ge:val p a≤val p (a+offset a N r):=by
      unfold val;exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) _
    have win:=WalletBinaryScalar.binary_word rel (large.trans_le (Nat.mul_le_mul_left _ ge)) scalar
    exact miss (z.2.1 ▸ win)
  · intro r hr t ht eq
    have u:=locate a (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    have v:=locate a (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)
    exact u.2.1.symm.trans ((congrArg (fun w=>(a+w)%N) eq).trans v.2.1)
#print axioms exact_far
#print axioms lower
#print axioms upper
end
end CollatzConjecture.WalletPhysicalWordCounts

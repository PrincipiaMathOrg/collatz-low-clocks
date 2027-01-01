import Collatz.Community.Ledger.OriginalSparseEvenCensus
import Collatz.Community.Ledger.TriplingFullHorizonBallotCensus
namespace CollatzConjecture.OriginalSparseEvenBinomial
open Finset
open OriginalSparseEvenCriterion (gate clock grade Keep five)
open OriginalSparseEvenCensus (kept)

/-- The retained arithmetic set really contains each complete high-odd binomial slice. -/
theorem lower {n k : ℕ} (slope : 2^(20*n)≤3^k) :
    (20*n).choose k ≤ ((kept (2*2^(20*n))).filter (fun q=>2^(20*n)≤q)).card :=by
  classical
  let H:=20*n
  let M:=2^H
  have mp : 0<M :=Nat.two_pow_pos H
  let enc (i : Fin M) : Fin M:=⟨(1+27*(M+i.val))%M,Nat.mod_lt _ mp⟩
  have cop : M.Coprime 27 :=(show (2:ℕ).Coprime 27 by decide).pow_left _
  have inj : Function.Injective enc :=by
    intro i j eq
    have congr : 1+27*(M+i.val)≡1+27*(M+j.val) [MOD M] :=congrArg Fin.val eq
    have plain:=Nat.ModEq.add_left_cancel' M ((Nat.ModEq.add_left_cancel' 1 congr).cancel_left_of_coprime cop)
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using plain)
  let E:=Equiv.ofBijective enc ((Finite.injective_iff_bijective).mp inj)
  let q (r : ℕ):=M+(E.symm ⟨r%M,Nat.mod_lt _ mp⟩).val
  have read (r : ℕ) : (1+27*q r)%M=r%M :=congrArg Fin.val (E.apply_symm_apply ⟨r%M,Nat.mod_lt _ mp⟩)
  have inside (r : ℕ) : M≤q r ∧ q r<2*M :=by
    have cap:=(E.symm ⟨r%M,Nat.mod_lt _ mp⟩).isLt
    unfold q;omega
  rw [←FullHorizonOccupancy.binomial_odd_count]
  apply card_le_card_of_injOn q
  · intro r hr
    obtain ⟨rr,od⟩:=mem_filter.mp hr
    have cap:=mem_range.mp rr
    have id:=read r
    rw [Nat.mod_eq_of_lt cap] at id
    have o : shortcutOddCount H (1+27*q r)=k :=by
      rw [←shortcutOddCount_mod_pow H (1+27*q r)]
      change shortcutOddCount H ((1+27*q r)%M)=k
      rw [id];exact od
    have aff:=shortcutSlope_mul_le_shortcutIterate H (1+27*q r)
    rw [shortcutSlope_eq_three_pow,o] at aff
    have high : 1+27*q r ≤ shortcutStep^[H] (1+27*q r) :=
      Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ slope).trans aff) mp
    have space:=inside r
    have nxt : q r<2^(20*(n+1)) :=by
      have e : (2:ℕ)^(20*(n+1))=M*2^20 :=by dsimp [M,H];rw [Nat.mul_succ,pow_add];norm_num
      rw [e];omega
    have qp : q r≠0 :=by omega
    have l:=(Nat.le_log2 qp).mpr space.1
    have u : (q r).log2<20*(n+1) :=by
      by_contra! bad
      exact nxt.not_ge ((Nat.pow_le_pow_right (by decide) bad).trans (Nat.log2_self_le qp))
    have gr : OriginalSparseEvenCriterion.grade (q r)=n :=by
      dsimp [OriginalSparseEvenCriterion.grade,H] at *;omega
    refine mem_filter.mpr ⟨?_,space.1⟩
    apply mem_filter.mpr
    refine ⟨mem_range.mpr space.2,Or.inl ?_⟩
    rw [clock,gr,Function.iterate_add_apply,(five _).1]
    unfold gate
    change 10+288*q r≤444^2*shortcutStep^[H] (1+27*q r)
    omega
  · intro r hr s hs eq
    have rc:=mem_range.mp (mem_filter.mp hr).1
    have sc:=mem_range.mp (mem_filter.mp hs).1
    have rr:=read r
    rw [eq,read s,Nat.mod_eq_of_lt rc,Nat.mod_eq_of_lt sc] at rr
    exact rr.symm
#print axioms lower
end CollatzConjecture.OriginalSparseEvenBinomial

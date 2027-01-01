import Collatz.Community.Ledger.WalletReducedLift
namespace CollatzConjecture.WalletContactCRT

theorem cofinal (d g z v centre bound : ℕ) (gz : g≤z)
    (old : v ≡ centre [MOD 3^g]) :
    ∃ k,bound≤v+(2^d*3^g)*k ∧ v+(2^d*3^g)*k ≡ centre [MOD 3^z] :=by
  have cop (a b : ℕ) : Nat.Coprime (2^a) (3^b):=
    ((by decide : Nat.Coprime 2 3).pow_left a).pow_right b
  obtain ⟨base,fb,ft⟩:=Nat.chineseRemainder (cop d z) v centre
  let high:=base+(2^d*3^z)*(v+bound)
  have enough : v+bound≤high:=by
    exact (Nat.le_mul_of_pos_left _ (by positivity : 0<2^d*3^z)).trans (Nat.le_add_left _ _)
  have basele : base≤high:=Nat.le_add_right _ _
  have tot : base ≡ high [MOD 2^d*3^z]:=
    (Nat.modEq_iff_exists_eq_add basele).mpr ⟨v+bound,rfl⟩
  have two : v ≡ high [MOD 2^d]:=fb.symm.trans (tot.of_dvd (dvd_mul_right _ _))
  have three : high ≡ centre [MOD 3^z]:=(tot.of_dvd (dvd_mul_left _ _)).symm.trans ft
  have short : v ≡ high [MOD 3^g]:=old.trans (three.of_dvd (Nat.pow_dvd_pow _ gz)).symm
  have both: v ≡ high [MOD 2^d*3^g]:=(Nat.modEq_and_modEq_iff_modEq_mul (cop d g)).mp ⟨two,short⟩
  obtain ⟨k,hk⟩:=(Nat.modEq_iff_exists_eq_add (show v≤high by omega)).mp both
  exact ⟨k,hk ▸ (show bound≤high by omega),hk ▸ three⟩

local notation "T" => shortcutStep

theorem trim {cap v y n i j : ℕ} (low : n≤cap) (big : 2*v≤cap)
    (hit : T^[i] y=T^[j] n) :
    ∃ m k : ℕ, k ≤ j ∧ m ≤ cap ∧ (v ≤ m ∨ k = 0) ∧ T^[i] y=T^[k] m :=by
  let F:=(Finset.range (j+1)).filter fun h=>T^[h] n≤cap
  have first : 0∈F:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simpa using low⟩
  let u:=F.max' ⟨0,first⟩
  have inside : u∈F:=Finset.max'_mem F _
  obtain ⟨idx,cheap⟩:=Finset.mem_filter.mp inside
  have hidx : u≤j:=Nat.lt_succ_iff.mp (Finset.mem_range.mp idx)
  have ht : T^[i] y=T^[j-u] (T^[u] n) :=by
    rw [←Function.iterate_add_apply,Nat.sub_add_cancel hidx,hit]
  refine ⟨T^[u] n,j-u,by omega,cheap,?_,ht⟩
  by_cases last : u=j
  · exact Or.inr (by omega)
  · left
    have nxt : cap<T^[u+1] n:=by
      by_contra! h
      have mem : u+1∈F:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩
      have contradiction : u+1≤u:=Finset.le_max' F _ mem
      omega
    have limit (x : ℕ) : T x≤2*x:=by unfold shortcutStep;split <;> omega
    rw [Function.iterate_succ_apply'] at nxt
    have l:=limit (T^[u] n)
    omega

#print axioms trim
#print axioms cofinal
end CollatzConjecture.WalletContactCRT

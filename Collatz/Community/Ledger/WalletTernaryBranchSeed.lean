import Collatz.Community.Ledger.WalletTernaryBranch
import Collatz.Community.Ledger.WalletFirstTernaryCells
import Collatz.Community.Ledger.WalletMixedPhaseRealization
namespace CollatzConjecture.WalletTernaryBranchSeed
open WalletTernaryBranch (owner Path clocks)
open WalletFirstTernaryCells (v191605861672201 valid_v191605861672201)
set_option exponentiation.threshold 2048

def base := 191605861672201
def funded (w : List (Fin 3)) (v : ℕ) : Prop :=
  ∃ d, 0<d ∧ d%v191605861672201.modulus=v191605861672201.ticket ∧ 2^w.length*d<owner v ∧
    shortcutStep^[clocks w+57] d=shortcutStep^[8] (9*owner v-1) ∧
    shortcutStep^[clocks w+57] (9*d-1)=shortcutStep^[8] (owner v)

theorem along {w v y} (seed : v%3^31=base) (path : Path w v y) : funded w y := by
  let k := v/3^31
  have loc : owner v=2098+2304*(191605861672201+3^31*k) := by
    have h := Nat.mod_add_div v (3^31)
    rw [seed] at h
    unfold base at h;unfold owner;dsimp [k];exact congrArg (fun z => 2098+2304*z) h.symm
  have cls : owner v%v191605861672201.dyadic=v191605861672201.residue := by
    rw [loc];change (2098+2304*(191605861672201+617673396283947*k))%256=50;omega
  have reg : v191605861672201.den*owner v+v191605861672201.minus =
      v191605861672201.plus+3^v191605861672201.t*(79+256*k) := by
    rw [loc];change 1*(2098+2304*(191605861672201+617673396283947*k))+0=2294120534866885+5559060566555523*(79+256*k);ring
  obtain ⟨d,dp,dm,cheap,hi,lo⟩ := WalletFiniteOwnerCells.delivers _ valid_v191605861672201 cls reg
  change d<1*owner v at cheap;rw [one_mul] at cheap
  change shortcutStep^[57] d=shortcutStep^[8] (9*owner v-1) at hi
  change shortcutStep^[57] (9*d-1)=shortcutStep^[8] (owner v) at lo
  obtain ⟨sz,low,high⟩ := WalletTernaryBranch.follows path
  have swap : 8+clocks w=clocks w+8 := by omega
  rw [swap,Function.iterate_add_apply] at low high
  refine ⟨d,dp,dm,(Nat.mul_lt_mul_of_pos_left cheap (by positivity)).trans_le sz,?_,?_⟩
  · rw [Function.iterate_add_apply,hi];exact high
  · rw [Function.iterate_add_apply,lo];exact low

theorem families (w : List (Fin 3)) :
    ∃ b<3^(28*w.length+31), ∀ z, funded w (b+3^(28*w.length+31)*z) := by
  obtain ⟨b,bound,all⟩ := WalletTernaryBranch.family w (a:=base) (t:=31) (by decide +kernel)
  refine ⟨b,bound,fun z=>?_⟩
  obtain ⟨v,seed,p⟩ := all z
  exact along seed p

theorem projected (i : Fin 3) (w : List (Fin 3)) (a e : ℕ) :
    ∃ r<3^(28*w.length+31),∀ z, funded (i::w)
      (WalletTernaryBranch.output i (a+2^e*(r+3^(28*w.length+31)*z))) := by
  obtain ⟨b,bound,all⟩ := WalletTernaryBranch.family w (a:=base) (t:=31) (by decide +kernel)
  let m := 3^(28*w.length+31)
  let n := 2^(WalletTernaryBranch.clock i+e)
  let A := WalletTernaryBranch.start i+2^(WalletTernaryBranch.clock i)*a
  have cop : n.Coprime m := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  obtain ⟨u,md⟩ := WalletMixedPhaseRealization.affine cop A b (by dsimp [m,n];positivity)
  refine ⟨u%m,Nat.mod_lt _ (by dsimp [m];positivity),fun z => ?_⟩
  let k := a+2^e*(u%m+m*z)
  have x : WalletTernaryBranch.input i k = A+n*(u%m+m*z) := by
    unfold WalletTernaryBranch.input;dsimp [k,A,n];rw [pow_add];ring
  have h : WalletTernaryBranch.input i k%m=b := by
    rw [x]
    have q : u%m+m*z ≡ u [MOD m] := by
      show (u%m+m*z)%m=u%m
      rw [Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod,Nat.mod_mod]
    exact Eq.trans (((q.mul_left n).add_left A).trans md) (Nat.mod_eq_of_lt bound)
  obtain ⟨v,rs,prior⟩ := all (WalletTernaryBranch.input i k/m)
  have atK := Nat.mod_add_div (WalletTernaryBranch.input i k) m
  rw [h] at atK
  change Path w v (b+m*(WalletTernaryBranch.input i k/m)) at prior
  rw [atK] at prior
  exact along rs (Path.step i k prior)

#print axioms along
#print axioms families
#print axioms projected
end CollatzConjecture.WalletTernaryBranchSeed

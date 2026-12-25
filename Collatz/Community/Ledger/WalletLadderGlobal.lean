import Collatz.Community.Ledger.WalletTernaryLadder
namespace CollatzConjecture.WalletLadderGlobal
open PairedWalk (Sparse)
open WalletLadderDensity (wins failures)
noncomputable section
open scoped Classical
def stride (G:ℕ):ℕ:=2^15*3^(217+G)
def missed (G N t:ℕ):Prop:=∀d:ℕ,t%2^d∉wins G N d
theorem anonymous (G N:ℕ):Sparse (missed G N):=by
  obtain ⟨L,lp,tail⟩:=WalletLadderDensity.tail
  apply PairedWalk.residue_sparse
  intro ε ep
  let q:=2*N+2*G+2
  obtain ⟨A,hA⟩:=exists_nat_gt ((q:ℝ)*L/ε)
  have ap:0<A:=Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hA)
  let d:=A^2
  have dp:0<d:=by dsimp [d];positivity
  refine ⟨2^d,failures G N d,by positivity,?_,?_⟩
  · have b:=tail G N d dp
    change ((A^2).sqrt:ℝ)*_≤(q:ℝ)*(L*2^d) at b
    rw [pow_two,Nat.sqrt_eq] at b
    have le:(q:ℝ)*L≤(A:ℝ)*ε:=(div_lt_iff₀ ep).mp hA |>.le
    have h:(q:ℝ)*(L*2^d)≤A*(ε*(2:ℝ)^d):=by
      rw [←mul_assoc,←mul_assoc];gcongr
    have x:=le_of_mul_le_mul_left (b.trans h) (show 0<(A:ℝ) by exact_mod_cast ap)
    exact_mod_cast x
  · intro t ht
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),ht d⟩
theorem cover (G:ℕ) {E:ℕ→Prop}
    (purchase:∀ d r, r∈wins G (stride G) d→∀ l,0<r+2^d*l→∀i<stride G,
      ¬E (5049+stride G*(r+2^d*l)+i)):
    Sparse E:=by
  let s:=stride G
  have sp:0<s:=by unfold s stride;positivity
  have early:Sparse (fun n=>n<5049+s):=by
    apply (PairedWalk.Sparse.finite (Finset.range (5049+s)) (fun i n=>n=i) (fun i _=>PairedWalk.Sparse.singleton i)).subset
    intro n hn;exact ⟨n,Finset.mem_range.mpr hn,rfl⟩
  have late:=PairedWalk.Sparse.finite (Finset.range s) (fun i n=>∃t,missed G s t ∧ n=(5049+i)+s*t)
    (fun i _=>(anonymous G s).image (5049+i) s)
  apply (early.union late).subset
  intro n hn
  by_cases e:n<5049+s
  · exact Or.inl e
  let t:=(n-5049)/s
  let i:=(n-5049)%s
  have split:i+s*t=n-5049:=Nat.mod_add_div _ _
  have iw:i<s:=Nat.mod_lt _ sp
  have back:n=5049+s*t+i:=by omega
  have tp:0<t:=by
    apply Nat.div_pos;omega;exact sp
  refine Or.inr ⟨i,Finset.mem_range.mpr iw,t,?_,by omega⟩
  intro d hit
  have p:=Nat.mod_add_div t (2^d)
  have ban:=purchase d (t%2^d) hit (t/2^d) (by simpa only [p] using tp) i iw
  rw [p] at ban
  exact ban (back▸hn)
#print axioms cover
end
end CollatzConjecture.WalletLadderGlobal

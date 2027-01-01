import Collatz.Community.Ledger.PairedWalkDensity
namespace CollatzConjecture.WalletFiniteOrbitTrace
open WalletPairedWords PairedWalk Filter Topology
noncomputable section
open scoped Classical

theorem eventually_sparse {E : ℕ → Prop} (cover : ∀ ε : ℝ,0<ε →
    ∃ (m B : ℕ) (S : Finset ℕ),0 < m ∧ (S.card:ℝ) ≤ ε*m ∧
      ∀ t,B≤t → E t → t%m∈S) : Sparse E :=by
  classical
  intro ε ep
  obtain ⟨m,B,S,mp,mass,out⟩:=cover (ε/4) (by positivity)
  obtain ⟨K,kb⟩:=exists_nat_ge ((B:ℝ)/(ε/2))
  refine ⟨max K m,?_⟩
  intro N hn a
  let R := fun t : ℕ => t%m∈S
  have both : hits E a N ≤ B + hits R a N :=by
    unfold hits
    have sub : ((Finset.range N).filter fun i=>E (a+i)) ⊆
        (Finset.range B) ∪ ((Finset.range N).filter fun i=>R (a+i)) :=by
      intro i hi
      obtain ⟨inside,e⟩:=Finset.mem_filter.mp hi
      by_cases early : a+i<B
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨inside,out _ (by omega) e⟩)
    convert ((Finset.card_le_card sub).trans (Finset.card_union_le _ _)) using 1 <;> simp [Finset.card_range] <;> congr 2
  have count := residue_cap (E:=R) mp S (fun _ h=>h) a N
  have cap : (hits E a N:ℝ) ≤ (B:ℝ)+(S.card:ℝ)*((N/m:ℕ)+1:ℝ) :=by
    exact_mod_cast both.trans (Nat.add_le_add_left count _)
  have kb' : (B:ℝ)≤(N:ℝ)*(ε/2) :=(div_le_iff₀ (by positivity)).mp
    (kb.trans (by exact_mod_cast (show K≤N by omega)))
  have block : (m:ℝ)*((N/m:ℕ)+1:ℝ) ≤ 2*N :=by
    exact_mod_cast (show m*(N/m+1)≤2*N by rw [mul_add,mul_one];have:=Nat.mul_div_le N m;omega)
  apply cap.trans
  nlinarith only [kb',mul_le_mul_of_nonneg_right mass (by positivity : (0:ℝ)≤(N/m:ℕ)+1),
    mul_le_mul_of_nonneg_left block ep.le]

def clip (M n : ℕ) := min (M+1) n

private theorem drop (n j : ℕ) : n≤2^j*shortcutStep^[j] n :=by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    have some : n≤2*shortcutStep n :=by
      unfold shortcutStep
      split <;> rename_i h
      · obtain ⟨u,hu⟩:=h;omega
      · have h' : n%2=1 :=by rw [Nat.even_iff] at h;omega
        omega
    rw [Function.iterate_succ_apply,pow_succ]
    calc n ≤ 2*shortcutStep n :=some
         _ ≤ 2*(2^j*shortcutStep^[j] (shortcutStep n)) :=Nat.mul_le_mul_left _ (ih _)
         _ = _ :=by ring
private theorem trace_of_join {M d x y : ℕ}
    (hx : 2^d*M < x) (hy : 2^d*M < y)
    (joined : shortcutStep^[d] x=shortcutStep^[d] y) :
    ∀ j,clip M (shortcutStep^[j] x)=clip M (shortcutStep^[j] y) :=by
  intro j
  by_cases after : d≤j
  · obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le after
    rw [Nat.add_comm d l,Function.iterate_add_apply,Function.iterate_add_apply,joined]
  have high (n : ℕ) (hn : 2^d*M<n) : M<shortcutStep^[j] n :=by
    by_contra! small
    have : 2^j≤2^d :=Nat.pow_le_pow_right (by decide) (by omega)
    exact hn.not_ge ((drop n j).trans (Nat.mul_le_mul this small))
  simp [clip,min_eq_left (show M+1 ≤ _ from high x hx),min_eq_left (show M+1 ≤ _ from high y hy)]

theorem compatible {p q : Arm} (comp : WalletPairedAll.Compatible p q) (M : ℕ) :
    Sparse fun t => ∃ j,clip M (shortcutStep^[j] (val p t)) ≠ clip M (shortcutStep^[j] (val q t)) :=by
  apply eventually_sparse
  intro ε ep
  obtain ⟨d,hd⟩:=((compatible_density comp).eventually_const_lt (by linarith : 1-ε<1)).exists
  let S:=Finset.range (2^d) \ words p q d
  refine ⟨2^d,2^d*M+1,S,by positivity,?_,?_⟩
  · have sub : words p q d ⊆ Finset.range (2^d) :=Finset.filter_subset _ _
    have card:=Finset.card_le_card sub
    rw [Finset.card_range] at card
    unfold S
    rw [Finset.card_sdiff_of_subset sub,Finset.card_range,Nat.cast_sub card]
    push_cast
    rw [fraction,lt_div_iff₀ (by positivity),count] at hd
    linarith
  · rintro t large ⟨j,neq⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
    intro word
    have joined:=(Finset.mem_filter.mp word).2 (t/2^d)
    rw [Nat.mod_add_div] at joined
    have start (a : Arm) : 2^d*M < val a t :=by
      obtain ⟨u,eq⟩:=a.odd
      have h : t ≤ a.slope*t :=Nat.le_mul_of_pos_left _ (by omega)
      unfold val;omega
    exact neq (trace_of_join (start p) (start q) joined j)

theorem window (M L : ℕ) : Sparse (fun t=>∃ i≤L,∃ j,
    clip M (shortcutStep^[j] t) ≠ clip M (shortcutStep^[j] (t+i))) :=by
  let E (i t : ℕ) := ∃ j,clip M (shortcutStep^[j] t) ≠ clip M (shortcutStep^[j] (t+i))
  have each (i : ℕ) : Sparse (E i) :=by
    let p : Arm := ⟨0,1,by decide⟩
    let q : Arm := ⟨i,1,by decide⟩
    have c : WalletPairedAll.Compatible p q :=⟨0,0,rfl⟩
    simpa [p,q,val,E,Nat.add_comm i] using compatible c M
  apply (Sparse.finite (Finset.range (L+1)) E (fun i _=>each i)).subset
  rintro t ⟨i,hi,bad⟩
  exact ⟨i,Finset.mem_range.mpr (by omega),bad⟩

#print axioms compatible
#print axioms window
end
end CollatzConjecture.WalletFiniteOrbitTrace

import Collatz.Community.Ledger.WalletAffineRibbon
namespace CollatzConjecture.WalletAffineRibbonCheck
open AffineMergeChecker WalletAffineRibbon
def Good (cut : ℤ) (d : ℕ) (V : List Aff) (lab : List ℕ) : Prop :=
  V.length = lab.length ∧ ∀ i j,i<V.length → j<V.length → lab.getD i 0=lab.getD j 0 →
    pass cut d (V.getD i z0)=pass cut d (V.getD j z0)
def Pos (V : List Aff) := ∀ f∈V,0<f.s
private theorem extend_pos {V : List Aff} (vp : Pos V) {f : Aff} (p : 0<f.s) :
    Pos (V++[f]) :=by
  intro g hg
  rcases List.mem_append.mp hg with h|h
  · exact vp g h
  · simpa [List.mem_singleton.mp h] using p
private theorem pointed {V : List Aff} (vp : Pos V) {i : ℕ} (hi : i<V.length) :
    0<(V.getD i z0).s :=by rw [List.getD_eq_getElem _ _ hi];exact vp _ (List.getElem_mem hi)
theorem good_extend {cut : ℤ} {d : ℕ} {V : List Aff} {lab : List ℕ} (g : Good cut d V lab)
    {i : ℕ} (hi : i < V.length) (x : Aff)
    (hx : pass cut d x=pass cut d (V.getD i z0)) :
    Good cut d (V ++ [x]) (lab ++ [lab.getD i 0]) := by
  obtain ⟨hl, g⟩ := g
  refine ⟨by simp [hl], ?_⟩
  have rep : ∀ a, a < (V ++ [x]).length → ∃ a', a' < V.length ∧
      (lab ++ [lab.getD i 0]).getD a 0 = lab.getD a' 0 ∧
      (pass cut d ((V ++ [x]).getD a z0)=pass cut d (V.getD a' z0)) := by
    intro a ha
    simp only [List.length_append, List.length_singleton] at ha
    rcases Nat.lt_or_ge a V.length with h | h
    · refine ⟨a, h, getD_append_lt _ _ (by omega), ?_⟩
      rw [getD_append_lt _ _ h]
    · have e : a = V.length := by omega
      subst e
      refine ⟨i, hi, ?_, ?_⟩
      · rw [hl, getD_append_eq]
      · rw [getD_append_eq]; exact hx
  intro a b ha hb hab
  obtain ⟨a', ha', la, pa⟩ := rep a ha
  obtain ⟨b', hb', lb, pb⟩ := rep b hb
  rw [pa, pb]
  exact g a' b' ha' hb' (la.symm.trans (hab.trans lb))

theorem good_merge {cut : ℤ} {d : ℕ} {V : List Aff} {lab : List ℕ} (g : Good cut d V lab)
    {i j : ℕ} (hi : i < V.length) (hj : j < V.length)
    (hij : pass cut d (V.getD i z0)=pass cut d (V.getD j z0)) :
    Good cut d V (merge lab (lab.getD i 0) (lab.getD j 0)) := by
  obtain ⟨hl, g⟩ := g
  refine ⟨by simp [merge, hl], ?_⟩
  intro a b ha hb hab
  unfold merge at hab
  rw [getD_map_lt _ 0 0 (by omega), getD_map_lt _ 0 0 (by omega)] at hab
  by_cases hay : lab.getD a 0 = lab.getD j 0 <;> by_cases hby : lab.getD b 0 = lab.getD j 0 <;>
    simp only [hay, hby, ite_true, ite_false] at hab
  · exact g a b ha hb (hay.trans hby.symm)
  · -- a ~ j ~ i ~ b
    exact (g a j ha hj hay).trans (hij.symm.trans (g i b hi hb hab))
  · exact (g a i ha hi hab).trans (hij.trans (g j b hj hb hby.symm))
  · exact g a b ha hb hab


theorem run_sound {H : List Aff} {cut : ℤ} {d : ℕ}
    (hH : ∀ h∈H,0<h.s ∧ h.a=1 ∧ grade h.s≠cut) :
    ∀ es V lab V' lab',Pos V → Good cut d V lab → run H 0 (2^d) es V lab=some (V',lab') →
      Pos V' ∧ Good cut d V' lab' ∧ ∃ W,V'=V++W
  | [], V, lab, V', lab', vp, g, hr => by
    simp only [run,Option.some.injEq,Prod.mk.injEq] at hr
    obtain ⟨rfl,rfl⟩:=hr;exact ⟨vp,g,[],by simp⟩
  | Edge.step i :: es, V, lab, V', lab', vp, g, hr => by
    simp only [run] at hr
    split_ifs at hr with hc
    obtain ⟨hi, hs⟩:=hc
    have sp:=pointed vp hi
    have g1:=good_extend g hi (V.getD i z0).step (propext (WalletAffineRibbon.step cut d _ sp hs))
    obtain ⟨vp',g2,W,hW⟩:=run_sound hH es _ _ V' lab'
      (extend_pos vp (WalletAffineClockGrade.step_grade _ sp hs).1) g1 hr
    exact ⟨vp',g2,[(V.getD i z0).step]++W,by rw [hW];simp⟩
  | Edge.paid h i :: es, V, lab, V', lab', vp, g, hr => by
    simp only [run] at hr
    split_ifs at hr with hc
    obtain ⟨hi,hh,he,ha⟩:=hc
    have hm : H.getD h z0 ∈ H :=by rw [List.getD_eq_getElem _ _ hh];exact List.getElem_mem hh
    have p:=pointed vp hi
    obtain ⟨hp,ha1,avoid⟩:=hH _ hm
    have obs : pass cut d (V.getD i z0).nine=pass cut d (V.getD i z0) :=by
      rw [he]
      exact propext (purchased hp ha1 avoid d)
    have g1:=good_extend g hi (V.getD i z0).nine obs
    have pn : 0<(V.getD i z0).nine.s :=by change 0<9*(V.getD i z0).s;omega
    obtain ⟨vp',g2,W,hW⟩:=run_sound hH es _ _ V' lab' (extend_pos vp pn) g1 hr
    exact ⟨vp',g2,[(V.getD i z0).nine]++W,by rw [hW];simp⟩
  | Edge.same i j :: es, V, lab, V', lab', vp, g, hr => by
    simp only [run] at hr
    split_ifs at hr with hc
    obtain ⟨hi,hj,he⟩:=hc
    exact run_sound hH es _ _ V' lab' vp (good_merge g hi hj (by rw [he])) hr

theorem check_sound {H : List Aff} (cert : Cert) {cut : ℤ} {d : ℕ} {V : List Aff} {lab : List ℕ}
    (fund : ∀ h∈H,0<h.s ∧ h.a=1 ∧ grade h.s≠cut)
    (vp : Pos V) (g : Good cut d V lab) (length : 1<V.length)
    (ok : check H cert 0 (2^d) V lab=true) :
    pass cut d (V.getD 0 z0)=pass cut d (V.getD 1 z0) :=by
  induction cert generalizing d V lab with
  | leaf es =>
    simp only [check] at ok
    split at ok
    · rename_i V' lab' hr
      obtain ⟨_,proof,W,rfl⟩:=run_sound fund es V lab V' lab' vp g hr
      have final:=of_decide_eq_true ok
      have eq:=proof.2 0 1 (by simp;omega) (by simp;omega) final.2
      rwa [getD_append_lt _ _ (by omega),getD_append_lt _ _ length] at eq
    · contradiction
  | split es c0 c1 ih0 ih1 =>
    simp only [check] at ok
    split at ok
    · rename_i V' lab' hr
      obtain ⟨pos,proof,W,rfl⟩:=run_sound fund es V lab V' lab' vp g hr
      obtain ⟨ev,od⟩:=Bool.and_eq_true_iff.mp ok
      have pp : Pos ((V++W).map (fun f=>f.sub 0)) :=by
        intro f mem
        obtain ⟨v,hv,rfl⟩:=List.mem_map.mp mem
        have:=pos _ hv
        change 0<2*v.s;omega
      have lift {i : ℕ} (hi : i<(V++W).length) :
          pass cut (d+1) (((V++W).map (fun f=>f.sub 0)).getD i z0)=pass cut d ((V++W).getD i z0) :=by
        rw [getD_map_lt _ z0 z0 hi]
        exact propext (WalletAffineRibbon.sub cut d _ (pointed pos hi))
      have gg : Good cut (d+1) ((V++W).map (fun f=>f.sub 0)) lab' :=by
        refine ⟨by rw [List.length_map];exact proof.1,?_⟩
        intro i j hi hj hij
        simp only [List.length_map] at hi hj
        rw [lift hi,lift hj]
        exact proof.2 i j hi hj hij
      have out:=ih0 pp gg (by simp;omega) (by simpa only [pow_succ',Nat.add_zero,Nat.mul_zero] using ev)
      rw [lift (by simp;omega),lift (by simp;omega)] at out
      rwa [getD_append_lt _ _ (by omega),getD_append_lt _ _ length] at out
    · contradiction

theorem root {H : List Aff} {B : Aff} (sp : 0<B.s) (cert : Cert)
    (ok : checkRoot H B cert=true) (cut : ℤ) (fund : ∀ h∈H,0<h.s ∧ h.a=1 ∧ grade h.s≠cut) :
    pass cut 0 B ↔ pass cut 0 B.nine :=by
  have p : Pos [B,B.nine] :=by
    intro f hf;simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · exact sp
    · change 0<9*B.s;omega
  have g : Good cut 0 [B,B.nine] [0,1] :=by
    refine ⟨rfl,?_⟩
    intro i j hi hj hij
    simp only [List.length_cons,List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> first | rfl | simp at hij
  exact Iff.of_eq (check_sound cert (d:=0) fund p g (by simp) ok)

theorem mandatory {H : List Aff} {B : Aff} (sp : 0<B.s) (cert : Cert)
    (ok : checkRoot H B cert=true) (fund : ∀ h∈H,0<h.s ∧ h.a=1)
    {j k : ℕ} (lo : shortcutStep^[j] B.a=1) (hi : shortcutStep^[k] B.nine.a=1)
    (cut : ℤ) (between : (grade B.s+score j B.a≤cut) ≠ (grade B.nine.s+score k B.nine.a≤cut)) :
    ∃ h∈H,grade h.s=cut :=by
  by_contra! h
  have edge:=root sp cert ok cut (fun g hg=>⟨(fund g hg).1,(fund g hg).2,h g hg⟩)
  rw [read lo,read hi] at edge
  exact between (propext (by simpa using edge))

#print axioms root
#print axioms mandatory
end CollatzConjecture.WalletAffineRibbonCheck

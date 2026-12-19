import Collatz.Community.Ledger.WalletAffineGermColor
namespace CollatzConjecture.WalletAffineGermCheck
open AffineMergeChecker WalletAffineGermColor
def Good (E : ℤ→Prop) (d t : ℕ) (V : List Aff) (lab : List ℕ) : Prop :=
  V.length = lab.length ∧ ∀ i j,i<V.length → j<V.length → lab.getD i 0=lab.getD j 0 →
    shade E d (V.getD i z0) t=shade E d (V.getD j z0) t
def Pos (V : List Aff) := ∀ f∈V,0<f.s
private theorem extend_pos {V : List Aff} (vp : Pos V) {f : Aff} (p : 0<f.s) :
    Pos (V++[f]) :=by
  intro g hg
  rcases List.mem_append.mp hg with h|h
  · exact vp g h
  · simpa [List.mem_singleton.mp h] using p
private theorem pointed {V : List Aff} (vp : Pos V) {i : ℕ} (hi : i<V.length) :
    0<(V.getD i z0).s :=by rw [List.getD_eq_getElem _ _ hi];exact vp _ (List.getElem_mem hi)
theorem good_extend {E : ℤ→Prop} {d t : ℕ} {V : List Aff} {lab : List ℕ} (g : Good E d t V lab)
    {i : ℕ} (hi : i < V.length) (x : Aff)
    (hx : shade E d x t=shade E d (V.getD i z0) t) :
    Good E d t (V ++ [x]) (lab ++ [lab.getD i 0]) := by
  obtain ⟨hl, g⟩ := g
  refine ⟨by simp [hl], ?_⟩
  have rep : ∀ a, a < (V ++ [x]).length → ∃ a', a' < V.length ∧
      (lab ++ [lab.getD i 0]).getD a 0 = lab.getD a' 0 ∧
      (shade E d ((V ++ [x]).getD a z0) t=shade E d (V.getD a' z0) t) := by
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

theorem good_merge {E : ℤ→Prop} {d t : ℕ} {V : List Aff} {lab : List ℕ} (g : Good E d t V lab)
    {i j : ℕ} (hi : i < V.length) (hj : j < V.length)
    (hij : shade E d (V.getD i z0) t=shade E d (V.getD j z0) t) :
    Good E d t V (merge lab (lab.getD i 0) (lab.getD j 0)) := by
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


theorem run_sound {H : List Aff} {E : ℤ→Prop} {d c t : ℕ}
    (hH : ∀ h∈H,0<h.s ∧ 0<h.a ∧ (shade E 0 h.nine (c+2^d*t) ↔ shade E 0 h (c+2^d*t))) :
    ∀ es V lab V' lab',Pos V → Good E d t V lab → run H c (2^d) es V lab=some (V',lab') →
      Pos V' ∧ Good E d t V' lab' ∧ ∃ W,V'=V++W
  | [], V, lab, V', lab', vp, g, hr => by
    simp only [run,Option.some.injEq,Prod.mk.injEq] at hr
    obtain ⟨rfl,rfl⟩:=hr;exact ⟨vp,g,[],by simp⟩
  | Edge.step i :: es, V, lab, V', lab', vp, g, hr => by
    simp only [run] at hr
    split_ifs at hr with hc
    obtain ⟨hi, hs⟩:=hc
    have sp:=pointed vp hi
    have g1:=good_extend g hi (V.getD i z0).step (propext (WalletAffineGermColor.step E d _ sp hs t))
    obtain ⟨vp',g2,W,hW⟩:=run_sound hH es _ _ V' lab'
      (extend_pos vp (WalletAffineClockGrade.step_grade _ sp hs).1) g1 hr
    exact ⟨vp',g2,[(V.getD i z0).step]++W,by rw [hW];simp⟩
  | Edge.paid h i :: es, V, lab, V', lab', vp, g, hr => by
    simp only [run] at hr
    split_ifs at hr with hc
    obtain ⟨hi,hh,he,ha⟩:=hc
    have hm : H.getD h z0 ∈ H :=by rw [List.getD_eq_getElem _ _ hh];exact List.getElem_mem hh
    have p:=pointed vp hi
    obtain ⟨hp,ha1,rel⟩:=hH _ hm
    let f:=H.getD h z0
    have obs : shade E d (V.getD i z0).nine t=shade E d (V.getD i z0) t :=by
      rw [he,WalletAffineGermColor.nine_at _ ha1]
      exact propext ((at_param E d f.nine (by change 0<9*f.s;change 0<f.s at hp;omega) c t).trans
        (rel.trans (at_param E d f hp c t).symm))
    have g1:=good_extend g hi (V.getD i z0).nine obs
    have pn : 0<(V.getD i z0).nine.s :=by change 0<9*(V.getD i z0).s;omega
    obtain ⟨vp',g2,W,hW⟩:=run_sound hH es _ _ V' lab' (extend_pos vp pn) g1 hr
    exact ⟨vp',g2,[(V.getD i z0).nine]++W,by rw [hW];simp⟩
  | Edge.same i j :: es, V, lab, V', lab', vp, g, hr => by
    simp only [run] at hr
    split_ifs at hr with hc
    obtain ⟨hi,hj,he⟩:=hc
    exact run_sound hH es _ _ V' lab' vp (good_merge g hi hj (by rw [he])) hr

theorem check_sound {H : List Aff} (cert : Cert) {E : ℤ→Prop} {d c t : ℕ} {V : List Aff} {lab : List ℕ}
    (fund : ∀ h∈H,0<h.s ∧ 0<h.a ∧ (shade E 0 h.nine (c+2^d*t) ↔ shade E 0 h (c+2^d*t)))
    (vp : Pos V) (g : Good E d t V lab) (length : 1<V.length)
    (ok : check H cert c (2^d) V lab=true) :
    shade E d (V.getD 0 z0) t=shade E d (V.getD 1 z0) t :=by
  induction cert generalizing d c t V lab with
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
      have key (b u : ℕ) (addr : t=b+2*u) (next : Cert)
          (ih : ∀ {d c t : ℕ} {V : List Aff} {lab : List ℕ},
            (∀ h∈H,0<h.s ∧ 0<h.a ∧ (shade E 0 h.nine (c+2^d*t) ↔ shade E 0 h (c+2^d*t))) →
            Pos V → Good E d t V lab → 1<V.length → check H next c (2^d) V lab=true →
            shade E d (V.getD 0 z0) t=shade E d (V.getD 1 z0) t)
          (child : check H next (c+2^d*b) (2*2^d) ((V++W).map (fun f=>f.sub b)) lab'=true) :
          shade E d (V.getD 0 z0) t=shade E d (V.getD 1 z0) t :=by
        have ff : ∀ h∈H,0<h.s ∧ 0<h.a ∧ (shade E 0 h.nine (c+2^d*b+2^(d+1)*u) ↔ shade E 0 h (c+2^d*b+2^(d+1)*u)) :=by
          rw [show c+2^d*b+2^(d+1)*u=c+2^d*t by rw [addr,pow_succ];ring];exact fund
        have pp : Pos ((V++W).map (fun f=>f.sub b)) :=by
          intro f mem;obtain ⟨v,hv,rfl⟩:=List.mem_map.mp mem
          have:=pos _ hv;change 0<2*v.s;omega
        have lift {i : ℕ} (hi : i<(V++W).length) :
            shade E (d+1) (((V++W).map (fun f=>f.sub b)).getD i z0) u=shade E d ((V++W).getD i z0) t :=by
          rw [getD_map_lt _ z0 z0 hi,addr];exact propext (WalletAffineGermColor.sub E d _ (pointed pos hi) b u)
        have gg : Good E (d+1) u ((V++W).map (fun f=>f.sub b)) lab' :=by
          refine ⟨by rw [List.length_map];exact proof.1,?_⟩
          intro i j hi hj hij
          simp only [List.length_map] at hi hj
          rw [lift hi,lift hj];exact proof.2 i j hi hj hij
        have out:=ih ff pp gg (by simp;omega) (by simpa only [pow_succ'] using child)
        rw [lift (by simp;omega),lift (by simp;omega)] at out
        rwa [getD_append_lt _ _ (by omega),getD_append_lt _ _ length] at out
      by_cases even : t%2=0
      · exact key 0 (t/2) (by omega) c0 (fun f p g l o=>ih0 f p g l o) (by simpa using ev)
      · exact key 1 (t/2) (by omega) c1 (fun f p g l o=>ih1 f p g l o) (by simpa using od)
    · contradiction

theorem root {H : List Aff} {B : Aff} (sp : 0<B.s) (cert : Cert)
    (ok : checkRoot H B cert=true) (E : ℤ→Prop) (t : ℕ)
    (fund : ∀ h∈H,0<h.s ∧ 0<h.a ∧ (shade E 0 h.nine t ↔ shade E 0 h t)) :
    shade E 0 B t ↔ shade E 0 B.nine t :=by
  have p : Pos [B,B.nine] :=by
    intro f hf;simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · exact sp
    · change 0<9*B.s;omega
  have g : Good E 0 t [B,B.nine] [0,1] :=by
    refine ⟨rfl,?_⟩
    intro i j hi hj hij
    simp only [List.length_cons,List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> first | rfl | simp at hij
  exact Iff.of_eq (check_sound cert (d:=0) (c:=0) (t:=t) (by simpa using fund) p g (by simp) ok)

#print axioms root
end CollatzConjecture.WalletAffineGermCheck

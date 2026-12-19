import Collatz.Community.Ledger.WalletAffineClockGrade
namespace CollatzConjecture.WalletAffineGraphDemand
open AffineMergeChecker
open WalletAffineClockGrade (observe tag Sync)
def Good (R' : ℕ) (V : List Aff) (lab : List ℕ) : Prop :=
  V.length = lab.length ∧ ∀ i j,i<V.length → j<V.length → lab.getD i 0=lab.getD j 0 →
    observe (V.getD i z0) R'=observe (V.getD j z0) R'
def Pos (V : List Aff) := ∀ f∈V,0<f.s
private theorem extend_pos {V : List Aff} (vp : Pos V) {f : Aff} (p : 0<f.s) :
    Pos (V++[f]) :=by
  intro g hg
  rcases List.mem_append.mp hg with h|h
  · exact vp g h
  · simpa [List.mem_singleton.mp h] using p
private theorem pointed {V : List Aff} (vp : Pos V) {i : ℕ} (hi : i<V.length) :
    0<(V.getD i z0).s :=by rw [List.getD_eq_getElem _ _ hi];exact vp _ (List.getElem_mem hi)
theorem good_extend {R' : ℕ} {V : List Aff} {lab : List ℕ} (g : Good R' V lab)
    {i : ℕ} (hi : i < V.length) (x : Aff)
    (hx : observe x R'=observe (V.getD i z0) R') :
    Good R' (V ++ [x]) (lab ++ [lab.getD i 0]) := by
  obtain ⟨hl, g⟩ := g
  refine ⟨by simp [hl], ?_⟩
  have rep : ∀ a, a < (V ++ [x]).length → ∃ a', a' < V.length ∧
      (lab ++ [lab.getD i 0]).getD a 0 = lab.getD a' 0 ∧
      (observe ((V ++ [x]).getD a z0) R'=observe (V.getD a' z0) R') := by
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

theorem good_merge {R' : ℕ} {V : List Aff} {lab : List ℕ} (g : Good R' V lab)
    {i j : ℕ} (hi : i < V.length) (hj : j < V.length)
    (hij : observe (V.getD i z0) R'=observe (V.getD j z0) R') :
    Good R' V (merge lab (lab.getD i 0) (lab.getD j 0)) := by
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


private theorem from_helper {f : Aff} {z : ℕ} (p : 0<f.s) (hp : 1≤f.a)
    (pay : Sync (f.eval z) (9*f.eval z-1)) : observe f.nine z=observe f z :=by
  rw [observe,observe,Aff.eval_nine _ hp]
  change tag (9*f.s) _=tag f.s _
  unfold tag
  rw [WalletAffineClockGrade.nine _ p]
  exact ((WalletAffineClockGrade.same (s:=f.s)).mpr pay).symm

theorem run_sound {H : List Aff} {c m R' : ℕ}
    (hH : ∀ h∈H,Sync (h.eval (c+m*R')) (9*h.eval (c+m*R')-1)) :
    ∀ es V lab V' lab',Pos V → Good R' V lab → run H c m es V lab=some (V',lab') →
      Pos V' ∧ Good R' V' lab' ∧ ∃ W,V'=V++W
  | [], V, lab, V', lab', vp, g, hr => by
    simp only [run,Option.some.injEq,Prod.mk.injEq] at hr
    obtain ⟨rfl,rfl⟩:=hr;exact ⟨vp,g,[],by simp⟩
  | Edge.step i :: es, V, lab, V', lab', vp, g, hr => by
    simp only [run] at hr
    split_ifs at hr with hc
    obtain ⟨hi, hs⟩:=hc
    have sp:=pointed vp hi
    have g1:=good_extend g hi (V.getD i z0).step (WalletAffineClockGrade.step _ sp hs _)
    obtain ⟨vp',g2,W,hW⟩:=run_sound hH es _ _ V' lab'
      (extend_pos vp (WalletAffineClockGrade.step_grade _ sp hs).1) g1 hr
    exact ⟨vp',g2,[(V.getD i z0).step]++W,by rw [hW];simp⟩
  | Edge.paid h i :: es, V, lab, V', lab', vp, g, hr => by
    simp only [run] at hr
    split_ifs at hr with hc
    obtain ⟨hi,hh,he,ha⟩:=hc
    have hm : H.getD h z0 ∈ H :=by rw [List.getD_eq_getElem _ _ hh];exact List.getElem_mem hh
    have p:=pointed vp hi
    have fund : Sync ((V.getD i z0).eval R') (9*(V.getD i z0).eval R'-1) :=by
      rw [he,Aff.eval_at];exact hH _ hm
    have g1:=good_extend g hi (V.getD i z0).nine (from_helper p ha fund)
    have pn : 0<(V.getD i z0).nine.s :=by change 0<9*(V.getD i z0).s;omega
    obtain ⟨vp',g2,W,hW⟩:=run_sound hH es _ _ V' lab' (extend_pos vp pn) g1 hr
    exact ⟨vp',g2,[(V.getD i z0).nine]++W,by rw [hW];simp⟩
  | Edge.same i j :: es, V, lab, V', lab', vp, g, hr => by
    simp only [run] at hr
    split_ifs at hr with hc
    obtain ⟨hi,hj,he⟩:=hc
    exact run_sound hH es _ _ V' lab' vp (good_merge g hi hj (by rw [he])) hr

theorem check_sound {H : List Aff} (cert : Cert) {c m z : ℕ} {V : List Aff} {lab : List ℕ}
    (fund : ∀ f∈H,Sync (f.eval (c+m*z)) (9*f.eval (c+m*z)-1))
    (vp : Pos V) (g : Good z V lab) (length : 1<V.length)
    (ok : check H cert c m V lab=true) :
    observe (V.getD 0 z0) z=observe (V.getD 1 z0) z :=by
  induction cert generalizing c m z V lab with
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
      have key (b t : ℕ) (zt : z=b+2*t) (next : Cert)
          (ih : ∀ {c m z : ℕ} {V : List Aff} {lab : List ℕ},
            (∀ f∈H,Sync (f.eval (c+m*z)) (9*f.eval (c+m*z)-1)) →
            Pos V → Good z V lab → 1<V.length → check H next c m V lab=true →
            observe (V.getD 0 z0) z=observe (V.getD 1 z0) z)
          (child : check H next (c+m*b) (2*m) ((V++W).map (fun f=>f.sub b)) lab'=true) :
          observe (V.getD 0 z0) z=observe (V.getD 1 z0) z :=by
        subst z
        have addr : c+m*b+2*m*t=c+m*(b+2*t) :=by ring
        have ff : ∀ f∈H,Sync (f.eval (c+m*b+2*m*t)) (9*f.eval (c+m*b+2*m*t)-1) :=by rw [addr];exact fund
        have pp : Pos ((V++W).map (fun f=>f.sub b)) :=by
          intro f mem
          obtain ⟨v,hv,rfl⟩:=List.mem_map.mp mem
          have:=pos _ hv
          change 0<2*v.s;omega
        have gg : Good t ((V++W).map (fun f=>f.sub b)) lab' :=by
          refine ⟨by rw [List.length_map];exact proof.1,?_⟩
          intro i j hi hj hij
          simp only [List.length_map] at hi hj
          rw [getD_map_lt _ z0 z0 hi,getD_map_lt _ z0 z0 hj]
          exact (WalletAffineClockGrade.sub _ _ t b (pointed pos hi) (pointed pos hj)).mpr
            (proof.2 i j hi hj hij)
        have out:=ih ff pp gg (by simp;omega) child
        have zero : 0<(V++W).length :=by simp;omega
        have one : 1<(V++W).length :=by simp;omega
        rw [getD_map_lt _ z0 z0 zero,getD_map_lt _ z0 z0 one] at out
        have base:=(WalletAffineClockGrade.sub _ _ t b (pointed pos zero) (pointed pos one)).mp out
        rwa [getD_append_lt _ _ (by omega),getD_append_lt _ _ length] at base
      by_cases even : z%2=0
      · exact key 0 (z/2) (by omega) c0 (fun h p g l o=>ih0 h p g l o) (by simpa using ev)
      · exact key 1 (z/2) (by omega) c1 (fun h p g l o=>ih1 h p g l o) (by simpa using od)
    · contradiction

theorem necessity {H : List Aff} {B : Aff} (sp : 0<B.s) (ap : 1≤B.a) (cert : Cert)
    (checked : checkRoot H B cert=true) (R : ℕ)
    (fund : ∀ f∈H,Sync (f.eval R) (9*f.eval R-1)) :
    Sync (B.eval R) (9*B.eval R-1) :=by
  have p : Pos [B,B.nine] :=by
    intro f hf;simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · exact sp
    · change 0<9*B.s;omega
  have g : Good R [B,B.nine] [0,1] :=by
    refine ⟨rfl,?_⟩
    intro i j hi hj hij
    simp only [List.length_cons,List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> first | rfl | simp at hij
  have out:=check_sound cert (c:=0) (m:=1) (z:=R) (by simpa using fund) p g (by simp) checked
  change observe B R=observe B.nine R at out
  unfold observe at out
  rw [Aff.eval_nine B ap] at out
  unfold tag at out
  rw [show B.nine.s.factorization 2=B.s.factorization 2 from WalletAffineClockGrade.nine _ sp] at out
  exact WalletAffineClockGrade.same.mp out

#print axioms necessity
end CollatzConjecture.WalletAffineGraphDemand

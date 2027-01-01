import Collatz.Community.Ledger.AffineMergeChecker
namespace CollatzConjecture.WalletAffineTrail
open AffineMergeChecker

inductive Trail (H : List Aff) : Aff → Aff → Prop where
  | refl (f : Aff) : Trail H f f
  | step {f g : Aff} (even : f.s%2=0) (rest : Trail H f.step g) : Trail H f g
  | pay {f g : Aff} (idx : ℕ) (inbounds : idx<H.length) (member : f=H.getD idx z0)
      (pos : 1≤f.a) (rest : Trail H f.nine g) : Trail H f g

theorem append {H : List Aff} {x y z : Aff} (a : Trail H x y) (b : Trail H y z) : Trail H x z :=by
  induction a with
  | refl=>exact b
  | step h t ih=>exact .step h (ih b)
  | pay i hi m hp t ih=>exact .pay i hi m hp (ih b)

theorem steps (H : List Aff) (f : Aff) (n : ℕ) (div : 2^n∣f.s) : Trail H f (Aff.step^[n] f) :=by
  induction n generalizing f with
  | zero=>exact .refl _
  | succ n ih=>
    obtain ⟨t,eq⟩:=div
    rw [pow_succ'] at eq
    have even : f.s%2=0 :=by rw [eq,Nat.mul_assoc];omega
    rw [Function.iterate_succ_apply]
    apply Trail.step even;apply ih
    unfold Aff.step
    split <;> dsimp only <;> rw [eq]
    · exact ⟨t,by rw [Nat.mul_assoc];omega⟩
    · refine ⟨3*t,?_⟩
      rw [show 3*(2*2^n*t)=2*(2^n*(3*t)) by ring];omega

private def Done (H : List Aff) (V : List Aff) (lab : List ℕ) :=
  ∃ es V' l',run H 0 1 es V lab=some (V',l') ∧ 1<l'.length ∧ l'.getD 0 0=l'.getD 1 0

private theorem move {H : List Aff} {f g : Aff} (trail : Trail H f g)
    (V : List Aff) (lab : List ℕ) (i : ℕ) (hi : i<V.length) (len : lab.length=V.length)
    (start : V.getD i z0=f)
    (k : ∀ (W : List Aff) (extra : List ℕ) (j : ℕ), j<(V++W).length →
      (lab++extra).length=(V++W).length → (V++W).getD j z0=g →
      (lab++extra).getD j 0=lab.getD i 0 → Done H (V++W) (lab++extra)) : Done H V lab :=by
  induction trail generalizing V lab i with
  | refl=>
    simpa only [List.append_nil] using k [] [] i (by simpa) (by simpa) (by simpa) (by simp)
  | @step f g ev rest ih=>
    let x:=(V.getD i z0).step
    let l:=lab.getD i 0
    have idx : V.length<(V++[x]).length :=by simp
    have len' : (lab++[l]).length=(V++[x]).length :=by simp [len]
    have here : (V++[x]).getD V.length z0=f.step :=by rw [getD_append_eq];exact congrArg Aff.step start
    obtain ⟨es,vs,ls,r,good⟩:=ih (V++[x]) (lab++[l]) V.length idx len' here (by
      intro W e j hj hl hx hp
      rw [←len,getD_append_eq] at hp
      simpa only [List.append_assoc] using k ([x]++W) ([l]++e) j (by simpa [List.append_assoc] using hj)
        (by simpa [List.append_assoc] using hl) (by simpa [List.append_assoc] using hx)
        (by simpa [List.append_assoc,l] using hp))
    refine ⟨.step i::es,vs,ls,?_,good⟩
    simp only [run,if_pos (show i<V.length ∧ (V.getD i z0).s%2=0 from ⟨hi,start ▸ ev⟩)];exact r
  | @pay f g donor hd mem pos rest ih=>
    let x:=(V.getD i z0).nine
    let l:=lab.getD i 0
    have idx : V.length<(V++[x]).length :=by simp
    have len' : (lab++[l]).length=(V++[x]).length :=by simp [len]
    have here : (V++[x]).getD V.length z0=f.nine :=by rw [getD_append_eq];exact congrArg Aff.nine start
    obtain ⟨es,vs,ls,r,good⟩:=ih (V++[x]) (lab++[l]) V.length idx len' here (by
      intro W e j hj hl hx hp
      rw [←len,getD_append_eq] at hp
      simpa only [List.append_assoc] using k ([x]++W) ([l]++e) j (by simpa [List.append_assoc] using hj)
        (by simpa [List.append_assoc] using hl) (by simpa [List.append_assoc] using hx)
        (by simpa [List.append_assoc,l] using hp))
    refine ⟨.paid donor i::es,vs,ls,?_,good⟩
    have e : (H.getD donor z0).at_ 0 1=H.getD donor z0 :=by cases H.getD donor z0;simp [Aff.at_]
    simp only [run,if_pos (show i<V.length ∧ donor<H.length ∧ V.getD i z0=(H.getD donor z0).at_ 0 1 ∧ 1≤(V.getD i z0).a from ⟨hi,hd,
      (start.trans mem).trans e.symm,by rw [start];exact pos⟩)];exact r

theorem exists_cert {H : List Aff} {B g : Aff} (l : Trail H B g) (r : Trail H B.nine g) :
    ∃ c,checkRoot H B c=true :=by
  suffices done : Done H [B,B.nine] [0,1] by
    obtain ⟨es,vs,ls,run,valid⟩:=done
    exact ⟨.leaf es,by simp only [checkRoot,check,run,decide_eq_true valid]⟩
  apply move l [B,B.nine] [0,1] 0 (by simp) rfl rfl
  intro W ext i hi len left color
  let V:=[B,B.nine]++W
  let L:=[0,1]++ext
  apply move r V L 1 (by simp [V]) len (by simp [V])
  intro U extra j hj len2 right col
  let V':=V++U
  let L':=L++extra
  have h0 : 0<L.length :=by simp [L]
  have h1 : 1<L.length :=by simp [L]
  have li : i<L.length :=by change i<([0,1]++ext).length;rw [len];exact hi
  have hi' : i<V'.length :=by dsimp only [V'];rw [List.length_append];exact hi.trans_le (Nat.le_add_right ..)
  have vi : V'.getD i z0=V'.getD j z0 :=by rw [getD_append_lt _ _ hi,left,right]
  have c0 : L'.getD i 0=0 :=by rw [getD_append_lt _ _ li];exact color
  have c1 : L'.getD j 0=1 :=by exact col
  refine ⟨[.same i j],V',merge L' (L'.getD i 0) (L'.getD j 0),?_,?_,?_⟩
  · change run H 0 1 [.same i j] V' L'=some _
    rw [run,if_pos (show i<V'.length ∧ j<V'.length ∧ V'.getD i z0=V'.getD j z0 from ⟨hi',hj,vi⟩)];rfl
  · simp [merge,L',L]
  · unfold merge
    rw [getD_map_lt _ 0 0 (by simp [L',L]),getD_map_lt _ 0 0 (by simp [L',L]),c0,c1,
      getD_append_lt _ _ h0,getD_append_lt _ _ h1]
    rfl

#print axioms exists_cert
end CollatzConjecture.WalletAffineTrail

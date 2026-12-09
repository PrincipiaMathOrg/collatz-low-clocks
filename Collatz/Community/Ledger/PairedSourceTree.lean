import Collatz.Community.Ledger.PairedSourceOne

noncomputable section
namespace CollatzConjecture.PairedSourceTree
open Function

abbrev UnitOdd := {a : ℕ // Odd a ∧ a%3 ≠ 0}

private theorem strip {x y : ℕ} (hx : Odd x) (hy : Odd y) (e f : ℕ)
    (h : 2^e*x=2^f*y) : e=f ∧ x=y := by
  induction e generalizing f with
  | zero =>
    cases f with
    | zero => simpa using h
    | succ f =>
      rw [pow_zero,one_mul,pow_succ,show 2^f*2*y=2*(2^f*y) by ring] at h
      have hh := Nat.odd_iff.mp hx
      omega
  | succ e ih =>
    cases f with
    | zero =>
      rw [pow_zero,one_mul,pow_succ,show 2^e*2*x=2*(2^e*x) by ring] at h
      have hh := Nat.odd_iff.mp hy
      omega
    | succ f =>
      rw [pow_succ,pow_succ,show 2^e*2*x=2*(2^e*x) by ring,
        show 2^f*2*y=2*(2^f*y) by ring] at h
      obtain ⟨h₁,h₂⟩ := ih f (by omega)
      exact ⟨by omega,h₂⟩

private theorem halve (e x : ℕ) : shortcutStep^[e] (2^e*x)=x := by
  induction e with
  | zero => simp
  | succ e ih =>
    have he : Even (2*(2^e*x)) := ⟨2^e*x,by omega⟩
    rw [iterate_succ_apply,pow_succ,show 2^e*2*x=2*(2^e*x) by ring]
    have hs : shortcutStep (2*(2^e*x))=2^e*x := by rw [shortcutStep,ite_eq_left he];omega
    rw [hs,ih]

private def tag (i : Fin 2) : ℕ := 4+3*i.val

private theorem choose_edge (a : UnitOdd) (i : Fin 2) :
    ∃ e : Fin 6, (2^(e.val+1)*a.val)%9=tag i := by
  have table : ∀ r : Fin 9, r.val%3≠0 → ∀ b : Fin 2, ∃ e : Fin 6,
      (2^(e.val+1)*r.val)%9=tag b := by decide +kernel
  let r : Fin 9 := ⟨a.val%9,Nat.mod_lt _ (by decide)⟩
  obtain ⟨e,he⟩ := table r (by have := a.property.2; dsimp [r]; omega) i
  refine ⟨e,?_⟩
  simpa only [r,Nat.mul_mod_mod] using he

private def expn (a : UnitOdd) (i : Fin 2) := (choose_edge a i).choose

private theorem child_spec (a : UnitOdd) (i : Fin 2) :
    let v := 2^((expn a i).val+1)*a.val
    let b := v/3
    3*b+1=v ∧ Odd b ∧ b%3≠0 ∧ b≤32*a.val := by
  dsimp only
  let e := (expn a i).val
  let v := 2^(e+1)*a.val
  have hmod : v%9=tag i := (choose_edge a i).choose_spec
  have hi := i.isLt
  have hm : v%9=4 ∨ v%9=7 := by unfold tag at hmod;omega
  have he : e<6 := (expn a i).isLt
  have hb : 2^(e+1)≤64 := by
    exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega : e+1≤6)).trans (by decide)
  have hsize : v≤64*a.val := Nat.mul_le_mul_right _ hb
  have hpar : v=2*(2^e*a.val) := by dsimp [v];ring
  change 3*(v/3)+1=v ∧ Odd (v/3) ∧ v/3%3≠0 ∧ v/3≤32*a.val
  rw [Nat.odd_iff]
  omega

private def child (a : UnitOdd) (i : Fin 2) : UnitOdd :=
  ⟨(2^((expn a i).val+1)*a.val)/3,(child_spec a i).2.1,(child_spec a i).2.2.1⟩

private theorem child_inj {a b : UnitOdd} {i j : Fin 2} (h : child a i=child b j) :
    a=b ∧ i=j := by
  have hval := congrArg Subtype.val h
  have ha : 3*(child a i).val+1=2^((expn a i).val+1)*a.val := (child_spec a i).1
  have hb : 3*(child b j).val+1=2^((expn b j).val+1)*b.val := (child_spec b j).1
  have he := ha.symm.trans ((congrArg (fun x : ℕ => 3*x+1) hval).trans hb)
  have hs := strip a.property.1 b.property.1 _ _ he
  have hi := (choose_edge a i).choose_spec
  have hj := (choose_edge b j).choose_spec
  change (2^((expn a i).val+1)*a.val)%9=tag i at hi
  change (2^((expn b j).val+1)*b.val)%9=tag j at hj
  rw [he] at hi
  exact ⟨Subtype.ext hs.2,Fin.ext (by unfold tag at hi hj;omega)⟩

private theorem child_hit (a : UnitOdd) (i : Fin 2) :
    ∃ k : ℕ, shortcutStep^[k] (child a i).val=a.val := by
  let e := (expn a i).val
  have h : 3*(child a i).val+1=2*(2^e*a.val) := by
    exact (child_spec a i).1.trans (by dsimp [e];ring)
  have ho := Nat.not_even_iff_odd.mpr (child a i).property.1
  have hs : shortcutStep (child a i).val=2^e*a.val := by rw [shortcutStep,ite_eq_right ho];omega
  exact ⟨e+1,by rw [iterate_succ_apply,hs,halve]⟩

private theorem tree (d : ℕ) :
    ∃ f : Fin (2^d) → UnitOdd, Injective f ∧ ∀ i,
      (f i).val≤13*32^d ∧ ∃ k : ℕ, shortcutStep^[k] (f i).val=13 := by
  induction d with
  | zero =>
    refine ⟨fun _ => ⟨13,by decide,by decide⟩,?_,fun _ => ⟨by norm_num,0,rfl⟩⟩
    intro a b _
    exact Fin.ext (by have ha : a.val<1 := a.isLt;have hb : b.val<1 := b.isLt;omega)
  | succ d ih =>
    obtain ⟨f,hf,hdata⟩ := ih
    let p (i : Fin (2^(d+1))) : Fin (2^d) := ⟨i.val/2,by have h := i.isLt;have he : (2:ℕ)^(d+1)=2^d*2 := pow_succ _ _;omega⟩
    let bit (i : Fin (2^(d+1))) : Fin 2 := ⟨i.val%2,Nat.mod_lt _ (by decide)⟩
    refine ⟨fun i => child (f (p i)) (bit i),?_,?_⟩
    · intro i j h
      have hh := child_inj h
      have h1 := congrArg Fin.val (hf hh.1)
      have h2 := congrArg Fin.val hh.2
      exact Fin.ext (by dsimp [p,bit] at h1 h2;omega)
    · intro i
      obtain ⟨hbound,k,hk⟩ := hdata (p i)
      obtain ⟨t,ht⟩ := child_hit (f (p i)) (bit i)
      refine ⟨(child_spec _ _).2.2.2.trans ((Nat.mul_le_mul_left 32 hbound).trans_eq (by ring)),k+t,?_⟩
      rw [iterate_add_apply,ht,hk]

private theorem lift_exp (z : UnitOdd) : ∃ e : Fin 18, (2^e.val*z.val)%27=20 := by
  have table : ∀ r : Fin 27, r.val%3≠0 → ∃ e : Fin 18, (2^e.val*r.val)%27=20 := by decide +kernel
  let r : Fin 27 := ⟨z.val%27,Nat.mod_lt _ (by decide)⟩
  obtain ⟨e,he⟩ := table r (by have := z.property.2;dsimp [r];omega)
  exact ⟨e,by simpa only [r,Nat.mul_mod_mod] using he⟩

private def landing (z : UnitOdd) := 2^((lift_exp z).choose.val)*z.val
private def source (z : UnitOdd) := 23+32*(landing z/27)

private theorem landing_eq (z : UnitOdd) : landing z=20+27*(landing z/27) := by
  have h : landing z%27=20 := (lift_exp z).choose_spec
  omega

private theorem source_inj : Injective source := by
  intro x y h
  unfold source at h
  have hl : landing x=landing y := by have := landing_eq x;have := landing_eq y;omega
  exact Subtype.ext (strip x.property.1 y.property.1 _ _ hl).2

/-- Fixed-target paired predecessor production. The binary inverse tree
and residue lift implement the construction in project finding n-6295801174. -/
theorem paired_count (d : ℕ) : ∃ f : Fin (2^d) → ℕ, Injective f ∧ ∀ i,
    0<f i ∧ Odd (f i) ∧ f i≤13*2^18*32^d ∧
    (∃ a : ℕ, shortcutStep^[a] (f i)=1) ∧ (∃ b : ℕ, shortcutStep^[b] (9*f i+1)=10) := by
  obtain ⟨g,hg,hs⟩ := tree d
  refine ⟨source ∘ g,source_inj.comp hg,?_⟩
  intro i
  let z := g i
  let e := (lift_exp z).choose.val
  have he : e≤17 := by have := (lift_exp z).choose.isLt;dsimp [e];omega
  obtain ⟨hsize,k,hk⟩ := hs i
  have hL := landing_eq z
  have hbound : landing z≤2^17*z.val := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he)
  have hz : source z≤2^18*z.val := by unfold source;omega
  have h5 := PairedSourceOne.five_step_pair (landing z/27)
  rw [←hL] at h5
  have h13 : shortcutStep^[k+e] (landing z)=13 := by rw [iterate_add_apply];exact (congrArg (shortcutStep^[k]) (halve e z.val)).trans hk
  change 0<source z ∧ Odd (source z) ∧ source z≤_ ∧ _ ∧ _
  refine ⟨by unfold source;omega,Nat.odd_iff.mpr (by unfold source;omega),
    hz.trans ((Nat.mul_le_mul_left _ hsize).trans_eq (by ring)),?_,?_⟩
  · change ∃ a : ℕ, shortcutStep^[a] (source z)=1
    exact ⟨7+((k+e)+5),by rw [iterate_add_apply,iterate_add_apply,show shortcutStep^[5] (source z)=_ from h5.1,h13];decide⟩
  · change ∃ a : ℕ, shortcutStep^[a] (9*source z+1)=10
    exact ⟨2+((k+e)+5),by rw [iterate_add_apply,iterate_add_apply,show shortcutStep^[5] (9*source z+1)=_ from h5.2,h13];decide⟩

end CollatzConjecture.PairedSourceTree

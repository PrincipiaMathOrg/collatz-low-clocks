import Collatz.Community.Ledger.RelayTowerWords
import Collatz.Community.Ledger.IteratedTowerMeetings

/-!
# Density of terminating ordinary tower relays

The denominator is the canonical cofactor index. Long runs and long lists
are controlled independently by finite dyadic cylinders.
-/
namespace CollatzConjecture.RelayTowerDensity

open Finset Filter RelayTowerWords ShortTowerClockPopulation

private noncomputable def window (A : ℕ → Prop) (M : ℕ) : Finset ℕ := by
  classical
  exact (range M).filter A

private noncomputable def freq (A : ℕ → Prop) (M : ℕ) : ℝ := ((window A M).card : ℝ)/M

private noncomputable def wgt (e : ℕ) : ℝ := (1/2:ℝ)^e

private theorem wgt_add (a b : ℕ) : wgt (a+b)=wgt a*wgt b := pow_add .. 

private theorem ww (e : ℕ) : 0<wgt e := by unfold wgt;positivity

private theorem mem_window {A : ℕ → Prop} {M j : ℕ} : j ∈ window A M ↔ j<M ∧ A j := by
  classical
  simp only [window,mem_filter,mem_range]

private theorem freq_le {A B : ℕ → Prop} (h : ∀ j, A j → B j) (M : ℕ) : freq A M ≤ freq B M := by
  classical
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (show window A M ⊆ window B M by
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,h i (mem_filter.mp hi).2⟩)

private theorem freq_or {A B : ℕ → Prop} (M : ℕ) :
    freq (fun j => A j ∨ B j) M ≤ freq A M+freq B M ∧
    ((∀ j, A j → B j → False) → freq (fun j => A j ∨ B j) M=freq A M+freq B M) := by
  classical
  have u : window (fun j => A j ∨ B j) M=window A M∪window B M := by
    ext i; simp only [window,mem_filter,mem_range,mem_union];tauto
  unfold freq
  rw [u,←add_div,←Nat.cast_add]
  constructor
  · exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le ..) (Nat.cast_nonneg _)
  · intro hd
    have dis : Disjoint (window A M) (window B M) := disjoint_left.mpr (fun j a b =>
      hd j (mem_filter.mp a).2 (mem_filter.mp b).2)
    rw [card_union_of_disjoint dis]

private theorem class_limit {e r : ℕ} (rp : r < 2^e) :
    Tendsto (freq (fun j => j ≡ r [MOD 2^e])) atTop (nhds (wgt e)) := by
  let p:=2^e
  let A:=fun j => j ≡ r [MOD p]
  have pp : 0<p := by dsimp [p];positivity
  have block (k : ℕ) : (window A (p*k)).card=k := by
    have h:=count_residue (on:=fun j _ => A j) (J:=0) (n:=0) (K:=k) rp (fun i => by simp [A,p])
    have eq : window A (p*k)=members (fun j _ => A j) 0 (p*k) 0 := by
      ext j;rw [mem_window,mem_members];simp
    rw [eq];exact h
  have mono {M K : ℕ} (le : M ≤ K) : (window A M).card ≤ (window A K).card := by
    classical
    apply card_le_card
    intro i hi
    exact mem_window.mpr ⟨(mem_window.mp hi).1.trans_le le,(mem_window.mp hi).2⟩
  have value : wgt e=1/(p:ℝ) := by simp [wgt,p]
  rw [value]
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨L,large⟩:=exists_nat_gt (1/ε)
  refine ⟨L,fun M hm => ?_⟩
  have ml : 1/ε < M := large.trans_le (by exact_mod_cast hm)
  have mr : 0<(M:ℝ) := lt_trans (by positivity) ml
  have pr : 0<(p:ℝ) := by exact_mod_cast pp
  let k:=M/p
  let C:=(window A M).card
  have cut : p*k ≤ M := by rw [Nat.mul_comm];exact Nat.div_mul_le_self M p
  have upper : M ≤ p*(k+1) := by
    have de:=Nat.mod_add_div M p
    have rl:=Nat.mod_lt M pp
    dsimp only [k];rw [Nat.mul_succ];omega
  have lc : k ≤ C := (block k).symm.le.trans (mono cut)
  have uc : C ≤ k+1 := (mono upper).trans (block _).le
  have low : (M:ℝ) ≤ p*C+p := by
    have u:=(Nat.mul_le_mul_left p lc)
    rw [Nat.mul_succ] at upper
    exact_mod_cast (show M ≤ p*C+p by omega)
  have high : (p:ℝ)*C ≤ M+p := by
    have u:=Nat.mul_le_mul_left p uc
    rw [Nat.mul_succ] at u
    exact_mod_cast (show p*C ≤ M+p by omega)
  rw [Real.dist_eq]
  change |(C:ℝ)/M-1/p|<ε
  have close : |(C:ℝ)/M-1/p| ≤ 1/(M:ℝ) := by
    rw [abs_le]
    constructor <;> field_simp <;> nlinarith only [low,high]
  exact close.trans_lt ((div_lt_iff₀ mr).mpr (by have := (div_lt_iff₀ he).mp ml;nlinarith))

private def Lower (A : ℕ → Prop) (l : ℝ) : Prop :=
  ∃ (f : ℕ → ℝ) (x : ℝ), Tendsto f atTop (nhds x) ∧ l ≤ x ∧ ∀ M, f M ≤ freq A M
private def Upper (A : ℕ → Prop) (u : ℝ) : Prop :=
  ∃ (f : ℕ → ℝ) (x : ℝ), Tendsto f atTop (nhds x) ∧ x ≤ u ∧ ∀ M, freq A M ≤ f M
private def Bounds (A : ℕ → Prop) (l u : ℝ) : Prop := Lower A l ∧ Upper A u

private theorem exact_bounds {A : ℕ → Prop} {x : ℝ} (h : Tendsto (freq A) atTop (nhds x)) :
    Bounds A x x := ⟨⟨_,_,h,le_rfl,fun _ => le_rfl⟩,⟨_,_,h,le_rfl,fun _ => le_rfl⟩⟩

private theorem relax {A : ℕ → Prop} {l u l' u' : ℝ} (h : Bounds A l u)
    (lo : l' ≤ l) (hi : u ≤ u') : Bounds A l' u' := by
  obtain ⟨⟨f,x,lim,lt,lb⟩,⟨g,y,gim,gt,ub⟩⟩:=h
  exact ⟨⟨f,x,lim,lo.trans lt,lb⟩,⟨g,y,gim,gt.trans hi,ub⟩⟩

private theorem or_upper {A B : ℕ → Prop} {a b : ℝ} (ha : Upper A a) (hb : Upper B b) :
    Upper (fun j => A j ∨ B j) (a+b) := by
  obtain ⟨f,x,lf,uf,hf⟩:=ha
  obtain ⟨g,y,lg,ug,hg⟩:=hb
  exact ⟨_,_,lf.add lg,add_le_add uf ug,fun M => (freq_or M).1.trans (add_le_add (hf M) (hg M))⟩

private theorem or_bounds {A B : ℕ → Prop} {a b x y : ℝ} (ha : Bounds A a x) (hb : Bounds B b y)
    (dis : ∀ j, A j → B j → False) : Bounds (fun j => A j ∨ B j) (a+b) (x+y) := by
  refine ⟨?_,or_upper ha.2 hb.2⟩
  obtain ⟨f,i,lf,uf,hf⟩:=ha.1
  obtain ⟨g,j,lg,ug,hg⟩:=hb.1
  exact ⟨_,_,lf.add lg,add_le_add uf ug,fun M => ((freq_or M).2 dis) ▸ add_le_add (hf M) (hg M)⟩

private theorem upper_mono {A B : ℕ → Prop} {u : ℝ} (h : ∀ j, A j → B j) (ub : Upper B u) :
    Upper A u := by
  obtain ⟨f,x,lim,le,price⟩:=ub
  exact ⟨f,x,lim,le,fun M => (freq_le h M).trans (price M)⟩

private theorem lower_mono {A B : ℕ → Prop} {u : ℝ} (h : ∀ j, A j → B j) (lb : Lower A u) :
    Lower B u := by
  obtain ⟨f,x,lim,le,price⟩:=lb
  exact ⟨f,x,lim,le,fun M => (price M).trans (freq_le h M)⟩

private theorem empty_bounds {A : ℕ → Prop} (no : ∀ j, ¬ A j) : Bounds A 0 0 := by
  apply exact_bounds
  have z : freq A=fun _ => 0 := by
    funext M
    classical
    simp [freq,window,no]
  rw [z];exact tendsto_const_nhds

private theorem tendsto_of_bounds {A : ℕ → Prop} {x : ℝ}
    (approach : ∀ d : ℕ, Bounds A (x-2*wgt d) (x+2*wgt d)) :
    Tendsto (freq A) atTop (nhds x) := by
  have small : Tendsto (fun d : ℕ => 2*wgt d) atTop (nhds 0) := by
    simpa only [wgt,mul_zero] using (tendsto_const_nhds (x:= (2:ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨d,hd⟩:=(small.eventually (gt_mem_nhds (by linarith : (0:ℝ)<ε/2))).exists
  obtain ⟨⟨f,l,lf,lb,le⟩,⟨g,u,lg,ub,ue⟩⟩:=approach d
  have e₁:=lf.eventually (lt_mem_nhds (show x-ε<l by linarith))
  have e₂:=lg.eventually (gt_mem_nhds (show u<x+ε by linarith))
  filter_upwards [e₁,e₂] with M a b
  rw [Real.dist_eq,abs_lt]
  exact ⟨by have :=le M;linarith,by have :=ue M;linarith⟩

private def Trace : List Hop → (ℕ → Prop) → ℕ → Prop
  | [], Z, c => Z c
  | h::xs, Z, c => ∃ v : ℕ, 0<v ∧ h.head.left*c+h.head.bias=2^h.clock*v ∧
      Trace xs Z (h.output*v)

private theorem trace_mono {X Y : ℕ → Prop} (h : ∀ c, X c → Y c) (xs : List Hop) :
    ∀ c, Trace xs X c → Trace xs Y c := by
  induction xs with
  | nil => exact h
  | cons hop xs ih => rintro c ⟨v,p,e,z⟩;exact ⟨v,p,e,ih _ z⟩

private theorem append_iff (xs ys : List Hop) (c : ℕ) :
    Accept (xs++ys) c ↔ Trace xs (Accept ys) c := by
  induction xs generalizing c with
  | nil => rfl
  | cons h xs ih =>
    constructor <;> rintro ⟨v,p,e,z⟩
    · exact ⟨v,p,e,(ih _).mp z⟩
    · exact ⟨v,p,e,(ih _).mpr z⟩

private theorem elapsed_append (xs ys : List Hop) :
    elapsed (xs++ys)=elapsed xs+elapsed ys := by
  induction xs with
  | nil => simp [elapsed]
  | cons h xs ih => simp [elapsed,ih,Nat.add_assoc]

open private lift_class from Collatz.Community.Ledger.RelayTowerWords

private theorem path_class (xs : List Hop) {Z : ℕ → Prop} {s k : ℕ}
    (terminal : ∀ c, Z c ↔ c ≡ s [MOD 2^k]) :
    ∃ r, ∀ c, Trace xs Z c ↔ c ≡ r [MOD 2^(elapsed xs+k)] := by
  induction xs with
  | nil => exact ⟨s,by simpa only [Trace,elapsed,Nat.zero_add] using terminal⟩
  | cons h xs ih =>
    obtain ⟨u,prior⟩:=ih
    have lc : (2^h.clock*2^(elapsed xs+k)).Coprime h.head.left := by
      rw [←pow_add]
      cases e:h.head <;> simp only [Head.left]
      · simp
      · exact (by decide : Nat.Coprime 2 9).pow_left _
    have oc : (2^(elapsed xs+k)).Coprime h.output := (by decide : Nat.Coprime 2 3).pow _ _
    have bp : 0<h.head.bias := by cases h.head <;> decide
    obtain ⟨r,_,op⟩:=lift_class (t:=u) bp (by positivity) (by positivity) oc lc
    have eq : 2^(elapsed (h::xs)+k)=2^h.clock*2^(elapsed xs+k) := by
      simp only [elapsed,Nat.add_assoc,pow_add (2:ℕ) h.clock]
    refine ⟨r,fun c => ?_⟩
    rw [eq,←op]
    exact ⟨fun ⟨v,p,e,z⟩ => ⟨v,p,e,(prior _).mp z⟩,
      fun ⟨v,p,e,z⟩ => ⟨v,p,e,(prior _).mpr z⟩⟩

private abbrev ray (g W j : ℕ) := 3^g*(W+12*j)

private theorem crest_upper {Z : ℕ → Prop} {g W e r : ℕ} (ph : (3^g*W)%4=1)
    (subset : ∀ j, Z j → ray g W j ≡ r [MOD 2^(e+2)]) : Upper Z (wgt e) := by
  let p:=2^e
  have per : 2^(e+2)=4*p := by dsimp [p];rw [pow_add];ring
  have wf : 3^g*W=1+4*((3^g*W)/4) := by omega
  have cf (j : ℕ) : ray g W j=1+4*((3^g*W)/4+3^(g+1)*j) := by
    calc ray g W j=3^g*W+12*3^g*j := by unfold ray;ring
         _=(1+4*((3^g*W)/4))+12*3^g*j := congrArg (·+12*3^g*j) wf
         _=_ := by rw [pow_succ];ring
  obtain ⟨b,bp,addr⟩:=affine_residue (b:=(3^g*W)/4) (t:=r/4)
    (show 0<p by dsimp [p];positivity) ((by decide : Nat.Coprime 2 3).pow e (g+1))
  apply upper_mono (B:=fun j => j ≡ b [MOD p]) _ (exact_bounds (class_limit bp)).2
  intro j h
  have eq:=subset j h
  rw [per,cf] at eq
  have small:=eq.of_dvd (dvd_mul_right 4 p)
  change (1+4*((3^g*W)/4+3^(g+1)*j))%4=r%4 at small
  have rf : r=1+4*(r/4) := by omega
  apply (addr j).mp
  exact Nat.ModEq.mul_left_cancel' (by decide : (4:ℕ)≠0)
    (Nat.ModEq.add_left_cancel' 1 (eq.trans (congrArg (·%(4*p)) rf)))

private def Done (g W : ℕ) (xs : List Hop) (j : ℕ) := Accept xs (ray g W j)
private def More (g W : ℕ) (xs : List Hop) (j : ℕ) :=
  ∃ (h : Hop) (ys : List Hop), Accept (xs++h::ys) (ray g W j)

private theorem done_bounds {g W : ℕ} (ph : (3^g*W)%4=1) {xs : List Hop} (ne : xs≠[]) :
    Bounds (Done g W xs) (wgt (elapsed xs)) (wgt (elapsed xs)) := by
  obtain ⟨r,hp,cls⟩:=ray_class ne g W ph
  have eq : Done g W xs=(fun j => j ≡ r [MOD 2^elapsed xs]) := funext fun j => propext (cls j)
  rw [eq];exact exact_bounds (class_limit hp)

private theorem more_upper {g W : ℕ} (ph : (3^g*W)%4=1) (xs : List Hop) :
    Upper (More g W xs) (wgt (elapsed xs)) := by
  obtain ⟨r,cl⟩:=path_class xs (Z:=fun c=>c%4=1) (k:=2) (s:=1) (fun _ => Iff.rfl)
  apply crest_upper ph (r:=r)
  rintro j ⟨h,ys,hit⟩
  apply (cl _).mp
  exact trace_mono (fun c a => source_phase (h:=h) (hs:=ys) a) xs _ ((append_iff _ _ _).mp hit)

private def Long (g W R : ℕ) (xs : List Hop) (hd : Head) (j : ℕ) :=
  Trace xs (fun c => 2^(R+hd.width) ∣ hd.left*c+hd.bias) (ray g W j)

private theorem long_upper {g W : ℕ} (ph : (3^g*W)%4=1) (xs : List Hop) (R : ℕ) (hd : Head) :
    Upper (Long g W R xs hd) (wgt (elapsed xs+(R+hd.width-2))) := by
  have co : (2^(R+hd.width)).Coprime hd.left := by
    cases hd <;> simp only [Head.left,Head.width]
    · simp
    · exact (by decide : Nat.Coprime 2 9).pow_left _
  obtain ⟨s,_,inv⟩:=affine_residue (b:=hd.bias) (t:=0) (by positivity) co
  have leaf (c : ℕ) : 2^(R+hd.width) ∣ hd.left*c+hd.bias ↔ c ≡ s [MOD 2^(R+hd.width)] := by
    rw [←Nat.modEq_zero_iff_dvd,Nat.add_comm (hd.left*c) hd.bias];exact inv c
  obtain ⟨a,cl⟩:=path_class xs leaf
  apply crest_upper ph (r:=a)
  intro j hit
  have hdw : 2 ≤ hd.width := by cases hd <;> decide
  rw [show elapsed xs+(R+hd.width-2)+2=elapsed xs+(R+hd.width) by omega]
  exact (cl _).mp hit

private theorem big_run {g W R j : ℕ} {xs ys : List Hop} {h : Hop} (large : R ≤ h.run)
    (hit : Accept (xs++h::ys) (ray g W j)) : Long g W R xs h.head j := by
  apply trace_mono (X:=Accept (h::ys)) _ xs _ ((append_iff _ _ _).mp hit)
  rintro c ⟨v,_,eqn,_⟩
  rw [eqn]
  exact dvd_trans (pow_dvd_pow 2 (show R+h.head.width ≤ h.clock by dsimp [Hop.clock];omega))
    (dvd_mul_right _ _)

private def Branch (g W : ℕ) (xs : List Hop) (h : Hop) (j : ℕ) : Prop :=
  ∃ ys : List Hop, Accept (xs++h::ys) (ray g W j)

private def Choices (g W : ℕ) (xs : List Hop) (R j : ℕ) : Prop :=
  ∃ h : Hop, h.run<R ∧ Branch g W xs h j

private theorem branch_split (g W : ℕ) (xs : List Hop) (h : Hop) :
    Branch g W xs h=(fun j => Done g W (xs++[h]) j ∨ More g W (xs++[h]) j) := by
  funext j;apply propext
  constructor
  · rintro ⟨ys,hit⟩
    cases ys with
    | nil => exact Or.inl hit
    | cons t ts => exact Or.inr ⟨t,ts,by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hit⟩
  · rintro (done|⟨t,ts,more⟩)
    · exact ⟨[],done⟩
    · exact ⟨t::ts,by simpa only [List.append_assoc,List.cons_append,List.nil_append] using more⟩

private theorem branch_diff {g W j : ℕ} {xs : List Hop} {h h' : Hop}
    (a : Branch g W xs h j) (b : Branch g W xs h' j) : h=h' := by
  obtain ⟨ys,ha⟩:=a
  obtain ⟨zs,hb⟩:=b
  exact (List.cons.inj (List.append_cancel_left (RelayTowerWords.unique ha hb))).1

private theorem branch_bounds {g W : ℕ} (ph : (3^g*W)%4=1) (xs : List Hop) (h : Hop) {l u : ℝ}
    (tail : Bounds (More g W (xs++[h])) (wgt (elapsed (xs++[h]))*l) (wgt (elapsed (xs++[h]))*u)) :
    Bounds (Branch g W xs h) (wgt h.clock*(wgt (elapsed xs)*(1+l)))
      (wgt h.clock*(wgt (elapsed xs)*(1+u))) := by
  have done:=done_bounds ph (xs:=xs++[h]) (by simp)
  have d:=or_bounds done tail (fun j a ⟨t,ts,b⟩ => by
    have e:=congrArg List.length (RelayTowerWords.unique a b)
    simp only [List.length_append,List.length_cons] at e
    omega)
  rw [branch_split]
  have eq : wgt (elapsed (xs++[h]))=wgt (elapsed xs)*wgt h.clock := by
    rw [elapsed_append,wgt_add];simp only [elapsed,Nat.add_zero]
  rw [eq] at d
  convert d using 1 <;> ring

private theorem choices_step (g W : ℕ) (xs : List Hop) (r : ℕ) :
    Choices g W xs (r+1)=
      (fun j => (Choices g W xs r j ∨ Branch g W xs ⟨.six,r⟩ j) ∨ Branch g W xs ⟨.seven,r⟩ j) := by
  funext j;apply propext
  constructor
  · rintro ⟨⟨head,n⟩,lt,br⟩
    change n<r+1 at lt
    by_cases early : n<r
    · exact Or.inl (Or.inl ⟨_,early,br⟩)
    have eq : n=r := by omega
    subst r
    cases head with
    | six => exact Or.inl (Or.inr br)
    | seven => exact Or.inr br
  · rintro ((⟨h,lt,br⟩|six)|seven)
    · exact ⟨h,by omega,br⟩
    · exact ⟨⟨.six,r⟩,by dsimp;omega,six⟩
    · exact ⟨⟨.seven,r⟩,by dsimp;omega,seven⟩

private noncomputable def mass (R : ℕ) : ℝ := 3/64*(1-wgt R)

private theorem mass_step (r : ℕ) :
    mass (r+1)=mass r+wgt (Hop.clock ⟨.six,r⟩)+wgt (Hop.clock ⟨.seven,r⟩) := by
  change 3/64*(1-wgt (r+1))=3/64*(1-wgt r)+wgt (r+6)+wgt (r+7)
  rw [wgt_add,wgt_add,wgt_add]
  norm_num [wgt];ring

private theorem choices_bounds {g W : ℕ} (xs : List Hop) (R : ℕ) {l u : ℝ}
    (each : ∀ h, Bounds (Branch g W xs h) (wgt h.clock*l) (wgt h.clock*u)) :
    Bounds (Choices g W xs R) (mass R*l) (mass R*u) := by
  induction R with
  | zero =>
    have d:=empty_bounds (A:=Choices g W xs 0) (fun _ ⟨_,h,_⟩ => by omega)
    simpa [mass,wgt] using d
  | succ r ih =>
    have no {h : Hop} (hr : h.run=r) (j : ℕ) (a : Choices g W xs r j) (b : Branch g W xs h j) : False := by
      obtain ⟨x,xl,br⟩:=a
      have e:=branch_diff br b
      rw [e,hr] at xl
      omega
    have a:=or_bounds ih (each ⟨.six,r⟩) (no rfl)
    have b:=or_bounds a (each ⟨.seven,r⟩) (fun j ch br => by
      rcases ch with prev|six
      · exact no rfl j prev br
      · have e:=branch_diff six br;cases e)
    rw [choices_step,mass_step]
    convert b using 1 <;> ring

private theorem more_cover {g W R j : ℕ} {xs : List Hop} (m : More g W xs j) :
    Choices g W xs R j ∨ (Long g W R xs .six j ∨ Long g W R xs .seven j) := by
  obtain ⟨h,ys,hit⟩:=m
  by_cases small : h.run<R
  · exact Or.inl ⟨h,small,ys,hit⟩
  have big:=big_run (R:=R) (by omega) hit
  cases e:h.head with
  | six => exact Or.inr (Or.inl (e ▸ big))
  | seven => exact Or.inr (Or.inr (e ▸ big))

private theorem scalar_bounds {f z : ℝ} (fp : 0 ≤ f) (zp : 0 ≤ z) :
    3/61-(f/2+z) ≤ 3/64*(1-z)*(1+3/61-(f+z)) ∧
      3/64*(1-z)*(1+3/61+(f+z))+(3/32)*z ≤ 3/61+(f/2+z) := by
  constructor <;> nlinarith only [fp,zp,mul_nonneg fp zp,sq_nonneg z]

private theorem estimate (g W : ℕ) (ph : (3^g*W)%4=1) (R d : ℕ) :
    ∀ xs : List Hop, Bounds (More g W xs)
      (wgt (elapsed xs)*(3/61-(wgt d+wgt R))) (wgt (elapsed xs)*(3/61+(wgt d+wgt R))) := by
  induction d with
  | zero =>
    intro xs
    have base : Bounds (More g W xs) 0 (wgt (elapsed xs)) :=
      ⟨⟨fun _ => 0,0,tendsto_const_nhds,le_rfl,fun M => by unfold freq;positivity⟩,more_upper ph xs⟩
    apply relax base
    · have c : 3/61-(wgt 0+wgt R) ≤ 0 := by
        have :=ww R;change 3/61-(1+wgt R) ≤ 0;linarith
      exact mul_nonpos_of_nonneg_of_nonpos (ww _).le c
    · have c : 1 ≤ 3/61+(wgt 0+wgt R) := by
        have :=ww R;change 1 ≤ 3/61+(1+wgt R);linarith
      simpa only [mul_one] using mul_le_mul_of_nonneg_left c (ww (elapsed xs)).le
  | succ d ih =>
    intro xs
    have ch:=choices_bounds xs R (fun h => branch_bounds ph xs h (ih (xs++[h])))
    have lb:=lower_mono (B:=More g W xs) (fun j ⟨h,_,ys,hit⟩ => ⟨h,ys,hit⟩) ch.1
    have ub:=upper_mono (fun _ h => more_cover h) (or_upper ch.2 (or_upper (long_upper ph xs R .six) (long_upper ph xs R .seven)))
    have scal:=scalar_bounds (ww d).le (ww R).le
    have step : wgt (d+1)=wgt d/2 := by rw [wgt_add];norm_num [wgt];ring
    have tails : wgt (elapsed xs+(R+Head.six.width-2))+wgt (elapsed xs+(R+Head.seven.width-2)) =
        wgt (elapsed xs)*((3/32)*wgt R) := by
      change wgt (elapsed xs+(R+6-2))+wgt (elapsed xs+(R+7-2))=_
      rw [show R+6-2=R+4 by omega,show R+7-2=R+5 by omega,wgt_add,wgt_add R 4,wgt_add,wgt_add R 5]
      norm_num [wgt];ring
    apply relax (show Bounds (More g W xs) _ _ from ⟨lb,ub⟩)
    · rw [step]
      calc _ ≤ wgt (elapsed xs)*(3/64*(1-wgt R)*(1+3/61-(wgt d+wgt R))) :=
             mul_le_mul_of_nonneg_left scal.1 (ww _).le
           _ = _ := by unfold mass;ring
    · rw [step,tails]
      calc _ = wgt (elapsed xs)*(3/64*(1-wgt R)*(1+3/61+(wgt d+wgt R))+(3/32)*wgt R) := by unfold mass;ring
           _ ≤ _ := mul_le_mul_of_nonneg_left scal.2 (ww _).le

/-- Canonical cofactor indices below M admitting a nonempty terminating relay list. -/
noncomputable def indices (g W M : ℕ) : Finset ℕ := window (More g W []) M

theorem mem_indices {g W M j : ℕ} :
    j ∈ indices g W M ↔ j<M ∧ ∃ xs : List Hop, xs≠[] ∧ Accept xs (3^g*(W+12*j)) := by
  rw [indices,mem_window]
  constructor
  · rintro ⟨lo,h,ys,hit⟩
    exact ⟨lo,h::ys,List.cons_ne_nil _ _,hit⟩
  · rintro ⟨lo,xs,ne,hit⟩
    obtain ⟨h,ys,rfl⟩:=List.exists_cons_of_ne_nil ne
    exact ⟨lo,h,ys,hit⟩

/-- The natural density of all nonempty terminating lists is exactly 3/61
on each fixed canonical cofactor ray. Both the number of relays and each
individual odd-run length are unrestricted. -/
theorem density (g W : ℕ) (ph : (3^g*W)%4=1) :
    Tendsto (fun M : ℕ => ((indices g W M).card : ℝ)/M) atTop (nhds (3/61:ℝ)) := by
  change Tendsto (freq (More g W [])) _ _
  apply tendsto_of_bounds
  intro d
  have b:=estimate g W ph d d []
  simpa only [elapsed,show wgt 0=1 by rfl,one_mul,←two_mul] using b

end CollatzConjecture.RelayTowerDensity

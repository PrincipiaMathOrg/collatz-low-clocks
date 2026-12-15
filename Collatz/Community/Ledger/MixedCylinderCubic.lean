import Collatz.Community.Ledger.MixedCylinderShare
namespace CollatzConjecture.MixedCylinderWindow
open Finset FullHorizonOccupancy FullHorizonShare TriplingOneFamilySparseRequests TriplingMersenneSupport
open RegistryParentCover OriginalSourceShareTransfer Classical
open private paper_strides log_sparse layer before physical_upper cylinder_layer before_succ from Collatz.Community.Ledger.MixedCylinderShare
attribute [local irreducible] paperRequests

open private prefixesPass_iff representative_cell from Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy
/-- Largest permitted entry across the literal finite paper request table. -/
def CoeffBound (B : ℕ) := 0 < B ∧ ∀ r ∈ paperRequests,
  r.parentBase ≤ B ∧ r.parentStride ≤ B ∧ r.sourceBase ≤ B ∧ r.sourceStride ≤ B

def cubicFactor (B : ℕ) := 96*B*(B*(6*B+3))^2

private theorem pow_top {n : ℕ} (h : 0<n) : 2^(n.log2+1)  ≤  2*n := by
  rw [pow_succ]
  have := Nat.log2_self_le h.ne'
  omega

private theorem cubic_window {B m P R N h v : ℕ} (_bp : 0 < B) (mp : 0 < m)
    (base : P ≤ B*m) (stride : m ≤ R ∧ R ≤ B*m) (src : N ≤ B*m)
    (modulus : 2^h*v  ≤  B*m) (odd : Odd v)
    (pre : ∀ i ≤ h, 2^i ≤ shortcutSlope i N)
    (F : ℕ → Prop) [DecidablePred F] (admit : ∀ t, Live (N+2^h*(v*t)) → F (P+R*t)) :
    ∃ D, 2^D  ≤  cubicFactor B*m^3 ∧ ∀ k,
      tot gateG k  ≤  ((Ico (2^(D+k)) (2^(D+k+1))).filter F).card := by
  let d := (P+2*R).log2+1
  let A := 2^d/R+1
  let H := N+2^h*v*(A+1)
  let C := H.log2+1
  let r := 2*C+1
  have rp := mp.trans_le stride.1
  have dp : P+2*R  ≤  2^d := Nat.lt_log2_self.le
  have du : 2^d  ≤  6*(B*m) := (pow_top (n:=P+2*R) (by omega)).trans (by omega)
  have div := Nat.mod_add_div (2^d) R
  have rem := Nat.mod_lt (2^d) rp
  have low : 2^d  ≤  R*A := by dsimp [A];rw [Nat.mul_add,Nat.mul_one];omega
  have high : P+R*(A+1)  ≤  2^(d+1) := by
    dsimp [A];simp only [Nat.mul_add,Nat.mul_one,pow_succ];omega
  have aLim : A ≤ 6*B+1 := by
    dsimp [A]
    apply Nat.add_le_add_right
    apply (Nat.div_le_iff_le_mul rp).2
    have hle : 6*(B*m)  ≤  (6*B)*R := by rw [← Nat.mul_assoc];exact Nat.mul_le_mul_left _ stride.1
    omega
  have topH : H  ≤  B*(6*B+3)*m := calc
    _  ≤  B*m + (B*m)*(6*B+2) :=
      Nat.add_le_add src (Nat.mul_le_mul modulus (by omega))
    _ = _ := by ring
  have hp : 0 < H := by dsimp [H];have := odd.pos;positivity
  have cp : 2^C  ≤  2*(B*(6*B+3)*m) := (pow_top hp).trans (Nat.mul_le_mul_left 2 topH)
  have size : H ≤ 2^(h+C) := Nat.lt_log2_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by dsimp [C];omega))
  have reserve : 2^(r+1+C)  ≤  3^(r+1) := calc
    _  ≤  2^(3*(C+1)) := Nat.pow_le_pow_right (by decide) (by dsimp [r];omega)
    _ = 8^(C+1) := by rw [pow_mul];norm_num
    _  ≤  9^(C+1) := Nat.pow_le_pow_left (by decide) _
    _ = 3^(r+1) := by rw [show r+1=2*(C+1) by dsimp [r];omega,pow_mul];norm_num
  refine ⟨d+r+1,?_,?_⟩
  · calc
      _ = 4 * 2^d * (2^C)^2 := by
        rw [show d+r+1=d+(C+C)+2 by dsimp [r];omega,pow_add,pow_add (2:ℕ) d,pow_add (2:ℕ) C];ring
      _  ≤  4*(6*(B*m))*(2*(B*(6*B+3)*m))^2 := by gcongr
      _ = _ := by unfold cubicFactor;ring
  · intro k
    have step := shifted_window N h v P R A d C (k+r+1) odd rp (Nat.succ_pos _)
      (Nat.succ_pos _) low high size pre F admit
    rw [show d+(k+r+1)=(d+r+1)+k by omega] at step
    exact (totG_le_totR C r k reserve).trans step

private theorem canonical_window {B : ℕ} (cb : CoeffBound B)
    (cs : List (ℕ × ℕ)) (mods : ∀ c ∈ cs, 0 < c.1) (test : cofinalTest paperRequests cs=true) :
    ∃ D, 2^D  ≤  cubicFactor B*(cylinderModulus ((144,10)::cs))^3 ∧ ∀ k,
      tot gateG k  ≤  (layer (fun b => S b ∧ ParentCylinder cs b) (D+k)).card := by
  let cases := (144,10)::cs
  have hall : ∀ c ∈ cases, 0 < c.1 := by simpa [cases] using mods
  simp only [cofinalTest,List.any_eq_true,List.mem_range,Bool.and_eq_true,
    inCylinder_iff,prefixesPass_iff] at test
  obtain ⟨r,hr,u,hu,hit,pre⟩ := test
  let m := cylinderPeriod cases r.parentStride
  have mp : 0 < m := cylinderPeriod_pos _ hall
  have mM : m  ≤  cylinderModulus cases := Nat.div_le_self _ _
  have cell := representative_cell hall hit
  have um : u%m=u := Nat.mod_eq_of_lt hu
  obtain ⟨pb,pr,sb,sr⟩ := cb.2 r hr
  have address {a b : ℕ} (ha : a ≤ B) (hb : b ≤ B) : a+b*u  ≤  B*m := by
    calc
      _  ≤  B+B*u := Nat.add_le_add ha (Nat.mul_le_mul_right _ hb)
      _ = B*(u+1) := by ring
      _  ≤  B*m := Nat.mul_le_mul_left _ (show u+1 ≤ m from hu)
  have rp := (paper_strides r hr).2
  have sp := (paper_strides r hr).1
  obtain ⟨v,fac,odd⟩ := odd_factor _ (Nat.mul_pos sp mp)
  let h := (r.sourceStride*m).factorization 2
  have modB : 2^h*v ≤ B*m := by rw [← fac];exact Nat.mul_le_mul_right _ sr
  have res := cubic_window cb.1 mp (address pb pr) ⟨Nat.le_mul_of_pos_left _ rp,Nat.mul_le_mul_right _ pr⟩
    (address sb sr) modB odd pre (fun b => S b ∧ ParentCylinder cs b) (by
      intro t live
      have se : source r (u+m*t)=source r u + 2^h*(v*t) := by
        rw [← Nat.mul_assoc,← fac];unfold source;ring
      have pe : parent r (u+m*t)=parent r u+r.parentStride*m*t := by unfold parent;ring
      change Live (source r u+2^h*(v*t)) at live
      rw [← se] at live
      change S (parent r u+r.parentStride*m*t) ∧ ParentCylinder cs (parent r u+r.parentStride*m*t)
      rw [← pe]
      have full : ParentCylinder cases (parent r (u+m*t)) := (cell _).2 ⟨t,by change _ = u%m+m*t;rw [um]⟩
      have both : ParentCylinder cs (parent r (u+m*t)) ∧ parent r (u+m*t)%144=10 := by
        simpa [cases,ParentCylinder,Nat.ModEq,and_comm] using full
      exact ⟨(log_sparse _).2 (sparse_of_request hr rp both.2 ((live_iff_drops live.1).1 live)),both.1⟩)
  obtain ⟨D,db,lower⟩ := res
  exact ⟨D,db.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mM 3)),lower⟩

private theorem cubic_layers (cs : List (ℕ × ℕ)) (D : ℕ)
    (window : ∀ k, tot gateG k ≤ (layer (fun b => S b ∧ ParentCylinder cs b) (D+k)).card)
    (e L : ℕ) (hl : D+4 ≤ L) :
    (actual (L+e)).card ≤ (528*2^(D+e+2))*((actual L).filter (ParentCylinder cs)).card := by
  obtain ⟨k,ek⟩ : ∃ k, L=D+k := ⟨L-D,by omega⟩
  have lower := window k
  rw [← ek] at lower
  rw [cylinder_layer]
  calc
    _ ≤ 528*tot gateG (L+e+2) := physical_upper (by omega)
    _ ≤ 528*(2^(D+e+2)*tot gateG k) := by
      apply Nat.mul_le_mul_left
      rw [show L+e+2=k+(D+e+2) by omega]
      exact tot_add_le _ _ _
    _ ≤ _ := by rw [← Nat.mul_assoc];exact Nat.mul_le_mul_left _ lower

private theorem cubic_cut (cs : List (ℕ × ℕ)) (D : ℕ)
    (window : ∀ k, tot gateG k ≤ (layer (fun b => S b ∧ ParentCylinder cs b) (D+k)).card)
    (X : ℕ) (hx : 2^(D+4) ≤ X) :
    (sites X).card ≤ (4257*2^D)*((sites X).filter (ParentCylinder cs)).card := by
  let p := fun b => S b ∧ ParentCylinder cs b
  let J := D+4
  have occ := window 0
  have empty : tot gateG 0=1 := by decide
  rw [empty,Nat.add_zero] at occ
  obtain ⟨b,hb⟩ := card_pos.mp occ
  obtain ⟨ib,good⟩ := mem_filter.mp hb
  obtain ⟨blo,bhi⟩ := mem_Ico.mp ib
  have one : 0 < (before p J).card := by
    apply card_pos.mpr
    have he : 2^(D+1) ≤ 2^J := Nat.pow_le_pow_right (by decide) (by dsimp [J];omega)
    exact ⟨b,mem_filter.mpr ⟨mem_Ico.mpr ⟨(Nat.two_pow_pos D).trans_le blo,bhi.trans_le he⟩,good⟩⟩
  have prefixBound (j : ℕ) (hj : J ≤ j) :
      (before S (j+1)).card ≤ (4257*2^D)*(before p j).card := by
    induction j,hj using Nat.le_induction with
    | base =>
      have cap : (before S (J+1)).card ≤ 2^(J+1) := by
        unfold before
        calc
          _ ≤ (Ico 1 (2^(J+1))).card := card_filter_le ..
          _ ≤ _ := by rw [Nat.card_Ico];exact Nat.sub_le ..
      have eq : 2^(J+1) = 32*2^D := by dsimp [J];rw [show D+4+1=D+5 by omega,pow_add];ring
      rw [eq] at cap
      exact cap.trans ((Nat.mul_le_mul_right (2^D) (by decide : 32 ≤ 4257)).trans
        (Nat.le_mul_of_pos_right _ one))
    | succ j hj ih =>
      have add := cubic_layers cs D window 1 j hj
      have eq : 528*2^(D+1+2)=4224*2^D := by rw [show D+1+2=D+3 by omega,pow_add];ring
      rw [eq,cylinder_layer] at add
      change (layer S (j+1)).card ≤ (4224*2^D)*(layer p j).card at add
      rw [before_succ S (j+1),before_succ p j,Nat.mul_add]
      exact Nat.add_le_add ih (add.trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (by decide : 4224 ≤ 4257))))
  have xp : 0 < X := (Nat.two_pow_pos _).trans_le hx
  have jl := (Nat.le_log2 xp.ne').2 hx
  have upper : sites X ⊆ before S (X.log2+1) := by
    intro n hn
    obtain ⟨mem,good⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp mem
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,hi.trans_lt Nat.lt_log2_self⟩,good⟩
  have lower : before p X.log2 ⊆ (sites X).filter (ParentCylinder cs) := by
    intro n hn
    obtain ⟨mem,hS,hC⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Ico.mp mem
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi.le.trans (Nat.log2_self_le xp.ne')⟩,hS⟩,hC⟩
  exact (card_le_card upper).trans ((prefixBound X.log2 jl).trans (Nat.mul_le_mul_left _ (card_le_card lower)))

/-- One simultaneous bound for every accepted parent cylinder and physical size.
The joint modulus includes the built-in profile. The selection may change with
the band or cutoff as long as that physical size satisfies the displayed bound. -/
theorem uniform_cubic (B : ℕ) (cb : CoeffBound B) (cs : List (ℕ × ℕ))
    (mods : ∀ c ∈ cs, 0 < c.1) (test : cofinalTest paperRequests cs=true) :
    let V := cubicFactor B*(cylinderModulus ((144,10)::cs))^3
    (∀ L, 16*V ≤ 2^L → (actual L).card ≤ (2112*V)*((actual L).filter (ParentCylinder cs)).card) ∧
    (∀ X, 16*V ≤ X → (sites X).card ≤ (4257*V)*((sites X).filter (ParentCylinder cs)).card) := by
  intro V
  obtain ⟨D,db,window⟩ := canonical_window cb cs mods test
  have thresh : 2^(D+4) ≤ 16*V := by
    rw [pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul_left 16 db
  constructor
  · intro L hl
    have minL := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 (thresh.trans hl)
    have cap := cubic_layers cs D window 0 L minL
    have eq : 528*2^(D+0+2)=2112*2^D := by rw [Nat.add_zero,pow_add];ring
    rw [eq,Nat.add_zero] at cap
    exact cap.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2112 db))
  · intro X hx
    exact (cubic_cut cs D window X (thresh.trans hx)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4257 db))

#print axioms uniform_cubic

private def entryBound (r : RequestRay) (upper : ℕ) :=
  max upper (max (max r.parentBase r.parentStride) (max r.sourceBase r.sourceStride))

/-- A coefficient bound computed from exactly the canonical table. -/
def paperCoefficientBound := paperRequests.foldr entryBound 1

theorem paper_coefficients : CoeffBound paperCoefficientBound := by
  have all (rs : List RequestRay) : 0 < rs.foldr entryBound 1 ∧ ∀ r ∈ rs,
      r.parentBase ≤ rs.foldr entryBound 1 ∧ r.parentStride ≤ rs.foldr entryBound 1 ∧
      r.sourceBase ≤ rs.foldr entryBound 1 ∧ r.sourceStride ≤ rs.foldr entryBound 1 := by
    induction rs with
    | nil => simp
    | cons a rs ih =>
      simp only [List.foldr_cons,entryBound]
      refine ⟨ih.1.trans_le (le_max_left ..),?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | h
      · exact ⟨by omega,by omega,by omega,by omega⟩
      · obtain ⟨h1,h2,h3,h4⟩ := ih.2 r h
        exact ⟨h1.trans (le_max_left ..),h2.trans (le_max_left ..),h3.trans (le_max_left ..),h4.trans (le_max_left ..)⟩
  exact all paperRequests

/-- The single table constant is fixed before the residue conditions or
physical cutoff are selected. -/
theorem paper_uniform_cubic (cs : List (ℕ × ℕ)) (mods : ∀ c ∈ cs, 0 < c.1)
    (test : cofinalTest paperRequests cs=true) :
    let V := cubicFactor paperCoefficientBound*(cylinderModulus ((144,10)::cs))^3
    (∀ L, 16*V ≤ 2^L → (actual L).card ≤ (2112*V)*((actual L).filter (ParentCylinder cs)).card) ∧
    (∀ X, 16*V ≤ X → (sites X).card ≤ (4257*V)*((sites X).filter (ParentCylinder cs)).card) :=
  uniform_cubic _ paper_coefficients cs mods test

#print axioms paper_uniform_cubic

end CollatzConjecture.MixedCylinderWindow

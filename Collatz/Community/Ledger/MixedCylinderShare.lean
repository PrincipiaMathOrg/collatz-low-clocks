import Collatz.Community.Ledger.RegistryOriginalComparison
import Collatz.Community.Ledger.OriginalSourceShareTransfer
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.RegistryRowZeroWordCount
import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy
import Collatz.Community.Ledger.FullHorizonClassShare

namespace CollatzConjecture.MixedCylinderWindow
open Function Finset FullHorizonShare FullHorizonOccupancy

private theorem live_at {N h v C L t y n : ℕ}
    (hn : n = N + 2^h*(v*t)) (hn0 : 0 < n) (hlt : n < 2^(h+L+C))
    (hpre : ∀ i ≤ h, 2^i ≤ shortcutSlope i N)
    (hy : Nat.ModEq (2^L) (shortcutStep^[h] n) y)
    (hpass : prefixPass (gateR L C) L y = true) (hL : 0 < L) : Live n := by
  have hlog : Nat.log2 n < h + L + C := (Nat.log2_lt hn0.ne').mpr hlt
  have hmod : ∀ i, i ≤ h → Nat.ModEq (2 ^ i) n N := by
    intro i hi
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hi
    rw [hn, he, pow_add, Nat.mul_assoc]
    exact Nat.add_mul_mod_self_left _ _ _
  have hx : n ≤ shortcutStep^[h] n := prefix_no_drop (hmod h le_rfl) (hpre h le_rfl)
  refine ⟨hn0, fun i hi => ?_⟩
  by_cases hih : i ≤ h
  · exact prefix_no_drop (hmod i hih) (hpre i hih)
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + h := ⟨i - h, by omega⟩
    rw [Function.iterate_add_apply]
    by_cases hjL : j ≤ L
    · have hg := gateR_spec (pass_at (gateR L C) hpass (by omega : 0 < j) hjL)
      have hstep : shortcutStep^[h] n ≤ shortcutStep^[j] (shortcutStep^[h] n) :=
        prefix_no_drop (hy.of_dvd (pow_dvd_pow 2 hjL))
          (by rw [shortcutSlope_eq_three_pow]; exact hg.1)
      exact hx.trans hstep
    · obtain ⟨e, rfl⟩ : ∃ e, j = e + L := ⟨j - L, by omega⟩
      rw [Function.iterate_add_apply]
      have hg := gateR_spec (pass_at (gateR L C) hpass hL le_rfl)
      have hz := reserve_gain hy (hg.2 rfl)
      have heC : e ≤ C := by omega
      have h1 := halving e (shortcutStep^[L] (shortcutStep^[h] n))
      have h2 : 2 ^ C * n ≤
          2 ^ C * shortcutStep^[e] (shortcutStep^[L] (shortcutStep^[h] n)) := by
        calc 2 ^ C * n ≤ 2 ^ C * shortcutStep^[h] n := Nat.mul_le_mul_left _ hx
          _ ≤ shortcutStep^[L] (shortcutStep^[h] n) := hz
          _ ≤ 2 ^ e * shortcutStep^[e] (shortcutStep^[L] (shortcutStep^[h] n)) := h1
          _ ≤ 2 ^ C * shortcutStep^[e] (shortcutStep^[L] (shortcutStep^[h] n)) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) heC)
      exact Nat.le_of_mul_le_mul_left h2 (by positivity)


private theorem shifted_lift (N h v k A y : ℕ) (odd : Odd v) (ap : 0 < A) :
    ∃ t, A*2^k ≤ t ∧ t < (A+1)*2^k ∧
      Nat.ModEq (2^k) (shortcutStep^[h] (N + 2^h*(v*t))) y := by
  obtain ⟨b,bl,bu,hit⟩ := lift_exists N h v k y odd
  let t := b+(A-1)*2^k
  have eq : (A-1)*2^k+2^k=A*2^k := by
    rw [← Nat.succ_mul,show (A-1).succ=A by omega]
  refine ⟨t,by dsimp [t];omega,by dsimp [t];rw [Nat.add_mul];simp;omega,?_⟩
  apply Nat.ModEq.trans _ hit
  rw [shortcutIterate_add_pow,shortcutIterate_add_pow]
  change (shortcutStep^[h] N + shortcutSlope h N*(v*t)) % 2^k =
    (shortcutStep^[h] N + shortcutSlope h N*(v*b)) % 2^k
  have e : shortcutStep^[h] N + shortcutSlope h N*(v*t) =
      (shortcutStep^[h] N + shortcutSlope h N*(v*b))+2^k*(shortcutSlope h N*v*(A-1)) := by
    dsimp [t];ring
  rw [e,Nat.add_mul_mod_self_left]

/-- Place a full ballot family in the chosen actual physical band. The
source address advances by 2^h v when the physical address advances by R. -/
theorem shifted_window (N h v P R A d C k : ℕ) (odd : Odd v) (rp : 0 < R)
    (ap : 0 < A) (kp : 0 < k) (lower : 2^d ≤ R*A)
    (upper : P+R*(A+1) ≤ 2^(d+1)) (size : N+2^h*v*(A+1) ≤ 2^(h+C))
    (hpre : ∀ i ≤ h, 2^i ≤ shortcutSlope i N)
    (F : ℕ → Prop) [DecidablePred F]
    (admit : ∀ t, Live (N+2^h*(v*t)) → F (P+R*t)) :
    tot (gateR k C) k ≤ ((Ico (2^(d+k)) (2^(d+k+1))).filter F).card := by
  classical
  unfold tot
  rw [← dyadic_ballot_total]
  choose t lo hi hit using fun y => shifted_lift N h v k A y odd ap
  apply card_le_card_of_injOn (fun y => P+R*t y)
  · intro y hy
    have ok := (mem_filter.mp hy).2
    have width (o m e : ℕ) (mp : 0 < m) (cap : o+m*(A+1) ≤ 2^e) :
        o+m*t y < 2^(e+k) := by
      rw [pow_add]
      calc
        _ < o+m*((A+1)*2^k) := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (hi y) mp) _
        _ ≤ (o+m*(A+1))*2^k := by
          have le := Nat.le_mul_of_pos_right o (Nat.two_pow_pos k)
          rw [Nat.add_mul o (m*(A+1)) _,Nat.mul_assoc m]
          omega
        _ ≤ _ := Nat.mul_le_mul_right _ cap
    have bnd : 2^(d+k) ≤ P+R*t y := calc
      _ = 2^d*2^k := pow_add .. 
      _ ≤ (R*A)*2^k := Nat.mul_le_mul_right _ lower
      _ ≤ R*t y := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ (lo y)
      _ ≤ _ := Nat.le_add_left .. 
    have top := width P R (d+1) rp upper
    have vp : 0 < v := odd.pos
    have sp : 0 < 2^h*v := Nat.mul_pos (by positivity) vp
    have lim := width N (2^h*v) (h+C) sp size
    rw [Nat.mul_assoc,show h+C+k=h+k+C by omega] at lim
    have tp : 0 < t y := (Nat.mul_pos ap (Nat.two_pow_pos k)).trans_le (lo y)
    have np : 0 < N+2^h*(v*t y) := by positivity
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨bnd,?_⟩,admit _ (live_at rfl np lim hpre (hit y) ok kp)⟩
    simpa only [show d+1+k=d+k+1 by omega] using top
  · intro x hx y hy eq
    have et : t x=t y := Nat.eq_of_mul_eq_mul_left rp (Nat.add_left_cancel eq)
    have a := hit x
    rw [et] at a
    have loeq : x%2^k=y%2^k := a.symm.trans (hit y)
    have xb := mem_Ico.mp (mem_filter.mp hx).1
    have yb := mem_Ico.mp (mem_filter.mp hy).1
    rw [pow_succ] at xb yb
    rw [Nat.mod_eq_sub_mod xb.1,Nat.mod_eq_of_lt (by omega : x-2^k < 2^k),
      Nat.mod_eq_sub_mod yb.1,Nat.mod_eq_of_lt (by omega : y-2^k < 2^k)] at loeq
    omega


theorem eventual_shifted (N h v P R : ℕ) (odd : Odd v) (rp : 0 < R)
    (hpre : ∀ i ≤ h, 2^i ≤ shortcutSlope i N)
    (F : ℕ → Prop) [DecidablePred F]
    (admit : ∀ t, Live (N+2^h*(v*t)) → F (P+R*t)) :
    ∃ D, ∀ m, tot gateG m ≤ ((Ico (2^(D+m)) (2^(D+m+1))).filter F).card := by
  let d := P+2*R
  let A := 2^d/R+1
  let C := N+2^h*v*(A+1)
  let r := 2*C+1
  have dp : P+2*R ≤ 2^d := (Nat.lt_two_pow_self (n:=d)).le
  have div := Nat.mod_add_div (2^d) R
  have rem := Nat.mod_lt (2^d) rp
  have low : 2^d ≤ R*A := by dsimp [A];rw [Nat.mul_add,Nat.mul_one];omega
  have high : P+R*(A+1) ≤ 2^(d+1) := by
    dsimp [A];simp only [Nat.mul_add,Nat.mul_one,pow_succ];omega
  have size : C ≤ 2^(h+C) := (Nat.lt_two_pow_self (n:=C)).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have reserve : 2^(r+1+C) ≤ 3^(r+1) := calc
    _ ≤ 2^(3*(C+1)) := Nat.pow_le_pow_right (by decide) (by dsimp [r];omega)
    _ = 8^(C+1) := by rw [pow_mul];norm_num
    _ ≤ 9^(C+1) := Nat.pow_le_pow_left (by decide) _
    _ = 3^(r+1) := by rw [show r+1=2*(C+1) by dsimp [r];omega,pow_mul];norm_num
  refine ⟨d+r+1,fun m => ?_⟩
  have step := shifted_window N h v P R A d C (m+r+1) odd rp (Nat.succ_pos _)
    (Nat.succ_pos _) low high size hpre F admit
  rw [show d+(m+r+1)=(d+r+1)+m by omega] at step
  exact (totG_le_totR C r m reserve).trans step

open TriplingMersenneSupport TriplingOneFamilySparseRequests RegistryRowZeroWordCount

private theorem paper_strides : ∀ r ∈ paperRequests, 0 < r.sourceStride ∧ 0 < r.parentStride := by
  intro r hr
  have b := OneFamilyPaperRequestBounds.paper_ray_bounds r hr
  refine ⟨?_,b.1⟩
  by_contra h
  have z : r.sourceStride=0 := by omega
  have cap := (b.2 (196609*r.sourceBase)).2.2
  unfold source parent at cap
  rw [z,zero_mul,add_zero] at cap
  have := Nat.le_mul_of_pos_left (196609*r.sourceBase) b.1
  omega

private theorem window_of_test (cs : List (ℕ × ℕ)) (mods : ∀ c ∈ cs, 0 < c.1)
    (test : cofinalTest paperRequests cs=true)
    (F : ℕ → Prop) [DecidablePred F]
    (accepts : ∀ b, ParentCylinder cs b → sparse (fun n => n.log2+1) paperRequests b=true → F b) :
    ∃ D, ∀ m, tot gateG m ≤ ((Ico (2^(D+m)) (2^(D+m+1))).filter F).card := by
  have co := (cofinalTest_iff _ _ paper_strides mods).1 test
  obtain ⟨r,hr,u,m,mp,cell,pre⟩ := (sparse_parentCylinder_cofinal_iff _ _ paper_strides mods).1 co
  obtain ⟨v,fac,odd⟩ := odd_factor _ (Nat.mul_pos (paper_strides r hr).1 mp)
  apply eventual_shifted (source r u) ((r.sourceStride*m).factorization 2) v (parent r u)
    (r.parentStride*m) odd (Nat.mul_pos (paper_strides r hr).2 mp) pre F
  intro t live
  have se : source r (u+m*t)=source r u + 2^((r.sourceStride*m).factorization 2)*(v*t) := by
    rw [← Nat.mul_assoc,← fac];unfold source;ring
  have pe : parent r (u+m*t)=parent r u+r.parentStride*m*t := by unfold parent;ring
  rw [← se] at live
  rw [← pe]
  have full := (cell _).2 ⟨t,rfl⟩
  have hit : ParentCylinder cs (parent r (u+m*t)) ∧ parent r (u+m*t)%144=10 := by
    simpa [ParentCylinder,Nat.ModEq,and_comm] using full
  exact accepts _ hit.1 (sparse_of_request hr (paper_strides r hr).2 hit.2
    ((live_iff_drops live.1).mp live))

open Classical in
private theorem row_bound {L : ℕ} (large : 4 ≤ L) :
    (rowZeroBand L).card ≤ 4 * tot gateG (L+2) := by
  apply le_trans _ ((dyadic_live_ballot_bound (L+2)).trans (totV_le_four_totG (L+2)))
  apply card_le_card_of_injOn (fun B => 4*B-1)
  · intro B hb
    obtain ⟨band,low,profile,live⟩ := mem_filter.mp hb
    obtain ⟨lo,hi⟩ := mem_Ico.mp band
    obtain ⟨q,hq⟩ : 16 ∣ 2^L := pow_dvd_pow 2 large
    have strict : 2^L < B := by omega
    apply mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩,live⟩
    · rw [pow_add];norm_num;omega
    · rw [show L+2+1=(L+1)+2 by omega,pow_add (2:ℕ) (L+1) 2];norm_num;omega
  · intro x hx y hy eq
    have lx := (mem_filter.mp hx).2.1
    have ly := (mem_filter.mp hy).2.1
    dsimp at eq
    omega

private def before (p : ℕ → Prop) [DecidablePred p] (j : ℕ) :=
  (Ico 1 (2^j)).filter p
private def layer (p : ℕ → Prop) [DecidablePred p] (j : ℕ) :=
  (Ico (2^j) (2^(j+1))).filter p

private theorem before_succ (p : ℕ → Prop) [DecidablePred p] (j : ℕ) :
    (before p (j+1)).card = (before p j).card + (layer p j).card := by
  unfold before layer
  have lo : 1 ≤ 2^j := Nat.two_pow_pos j
  have hi : 2^j ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [← Finset.Ico_union_Ico_eq_Ico lo hi, filter_union, card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro x hb hc
  have b := (mem_Ico.mp (mem_filter.mp hb).1).2
  have c := (mem_Ico.mp (mem_filter.mp hc).1).1
  omega

private theorem cutoff_of_shift (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (J K : ℕ) (bounds : ∀ j ≥ J, (layer p (j+1)).card ≤ K*(layer q j).card)
    (occup : ∃ b, 0<b ∧ q b) :
    ∃ C > 0, ∃ X₀, ∀ X ≥ X₀,
      ((Icc 1 X).filter p).card ≤ C*((Icc 1 X).filter q).card := by
  obtain ⟨b,bp,bq⟩ := occup
  let base := (before p (J+1)).card
  have sum (j : ℕ) (hj : J ≤ j) :
      (before p (j+1)).card ≤ base+K*(before q j).card := by
    induction j,hj using Nat.le_induction with
    | base => exact Nat.le_add_right _ _
    | succ j hj ih =>
      rw [before_succ p (j+1),before_succ q j,Nat.mul_add]
      have bound := bounds j hj
      omega
  refine ⟨base+K+1,by omega,max b (2^J),?_⟩
  intro X hX
  have xp : 0<X := lt_of_lt_of_le bp (le_trans (le_max_left ..) hX)
  have jlo : J ≤ X.log2 := (Nat.le_log2 xp.ne').mpr ((le_max_right ..).trans hX)
  have cap := sum _ jlo
  have low : before q X.log2 ⊆ (Icc 1 X).filter q := by
    intro x hx
    obtain ⟨hx,hq⟩ := mem_filter.mp hx
    have e := mem_Ico.mp hx
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨e.1,e.2.le.trans (Nat.log2_self_le xp.ne')⟩,hq⟩
  have high : (Icc 1 X).filter p ⊆ before p (X.log2+1) := by
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    have e := mem_Icc.mp hx
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨e.1,e.2.trans_lt Nat.lt_log2_self⟩,hp⟩
  have pos : 0 < ((Icc 1 X).filter q).card := Finset.card_pos.mpr
    ⟨b,mem_filter.mpr ⟨mem_Icc.mpr ⟨bp,(le_max_left ..).trans hX⟩,bq⟩⟩
  calc
    _ ≤ _ := card_le_card high
    _ ≤ _ := cap
    _ ≤ base+K*((Icc 1 X).filter q).card := Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (card_le_card low)) _
    _ ≤ _ := by
      have mul := Nat.le_mul_of_pos_right base pos
      rw [Nat.add_mul,Nat.add_mul,one_mul]
      omega
open RegistryParentCover TriplingPaperOccupancyCensus OriginalSourceShareTransfer Classical
attribute [local irreducible] paperRequests

private theorem physical_upper {L : ℕ} (h : 4 ≤ L) : (actual L).card ≤ 528*tot gateG (L+2) := by
  have upper := RegistryOriginalComparison.integer_comparison L
  have small := row_bound h
  omega

private theorem actual_layer (L : ℕ) : actual L = layer S L := rfl

private theorem cylinder_layer (cs : List (ℕ × ℕ)) (L : ℕ) :
    (actual L).filter (ParentCylinder cs) = layer (fun b => S b ∧ ParentCylinder cs b) L := by
  ext b
  simp only [actual, bandOf, layer, mem_filter,and_assoc]

private theorem log_sparse (b : ℕ) :
    S b ↔ sparse (fun n => n.log2+1) paperRequests b=true := by
  change sparse Nat.size paperRequests b=true ↔ _
  rw [sparse_size_eq_log2]

private theorem window_bounds (cs : List (ℕ × ℕ)) (mods : ∀ c ∈ cs, 0 < c.1)
    (test : cofinalTest paperRequests cs=true) :
    ∃ J, ∀ e, ∃ K>0, ∀ L≥J, (actual (L+e)).card ≤ K*((actual L).filter (ParentCylinder cs)).card := by
  obtain ⟨D,win⟩ := window_of_test cs mods test (fun b => S b ∧ ParentCylinder cs b)
    (fun b hc hs => ⟨(log_sparse b).2 hs,hc⟩)
  refine ⟨D+4,fun e => ⟨528*2^(D+e+2),by positivity,?_⟩⟩
  intro L hL
  obtain ⟨m,em⟩ : ∃ m, L = D+m := ⟨L-D,by omega⟩
  have lower := win m
  rw [← em] at lower
  rw [cylinder_layer]
  calc
    _ ≤ 528*tot gateG (L+e+2) := physical_upper (by omega)
    _ ≤ 528*(2^(D+e+2)*tot gateG m) := by
      apply Nat.mul_le_mul_left
      rw [show L+e+2=m+(D+e+2) by omega]
      exact tot_add_le _ _ _
    _ ≤ _ := by rw [← Nat.mul_assoc];exact Nat.mul_le_mul_left _ lower

private theorem sparse_cofinal : CofinalParents S := by
  intro H
  let j := H+1
  have growth := Nat.lt_two_pow_self (n:=TriplingMersenneArithmetic.exponent j+1)
  rw [TriplingMersenneArithmetic.power_eq] at growth
  dsimp [TriplingMersenneArithmetic.exponent,j] at growth
  exact ⟨_,by dsimp [j];omega,in_sparse j⟩

/-- A fixed simultaneous system of positive-modulus congruences receives a
positive fraction of the literal paper table in every sufficiently high band
exactly when the executable forced-prefix test accepts. -/
theorem cofinalTest_iff_band_share (cs : List (ℕ × ℕ)) (mods : ∀ c ∈ cs, 0 < c.1) :
    cofinalTest paperRequests cs=true ↔
      ∃ K>0, ∃ L₀, ∀ L≥L₀, (actual L).card ≤ K*((actual L).filter (ParentCylinder cs)).card := by
  constructor
  · intro test
    obtain ⟨J,h⟩ := window_bounds cs mods test
    obtain ⟨K,kp,bound⟩ := h 0
    exact ⟨K,kp,J,by simpa using bound⟩
  · rintro ⟨K,_,J,bound⟩
    apply (cofinalTest_iff _ _ paper_strides mods).2
    intro H
    obtain ⟨B,large,hs⟩ := sparse_cofinal (2^(H+J+1))
    have bp : B≠0 := (lt_of_le_of_lt (Nat.zero_le _) large).ne'
    have high := (Nat.le_log2 bp).2 large.le
    have hband : B ∈ actual B.log2 := mem_filter.mpr
      ⟨mem_Ico.mpr ⟨Nat.log2_self_le bp,Nat.lt_log2_self⟩,hs⟩
    have card := card_pos.mpr ⟨B,hband⟩
    have cmp := bound B.log2 (by omega)
    have pos : 0 < ((actual B.log2).filter (ParentCylinder cs)).card := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz,Nat.mul_zero] at cmp
      omega
    obtain ⟨b,hb⟩ := card_pos.mp pos
    obtain ⟨ha,inside⟩ := mem_filter.mp hb
    obtain ⟨band,good⟩ := mem_filter.mp ha
    have lo := (mem_Ico.mp band).1
    have sz := Nat.lt_two_pow_self (n:=B.log2)
    exact ⟨b,by omega,inside,(log_sparse b).1 good⟩

/-- Positive relative share also holds at arbitrary sufficiently large
physical cutoffs, including cutoffs inside an incomplete dyadic band. -/
theorem cofinalTest_cutoff_share (cs : List (ℕ × ℕ)) (mods : ∀ c ∈ cs, 0 < c.1)
    (test : cofinalTest paperRequests cs=true) :
    ∃ K>0, ∃ X₀, ∀ X≥X₀, (sites X).card ≤ K*((sites X).filter (ParentCylinder cs)).card := by
  obtain ⟨J,jb⟩ := window_bounds cs mods test
  obtain ⟨K,_,cap⟩ := jb 1
  obtain ⟨b,bp,inside,good⟩ := (cofinalTest_iff _ _ paper_strides mods).1 test 0
  obtain ⟨C,cp,M,all⟩ := cutoff_of_shift S (fun b => S b ∧ ParentCylinder cs b) J K
    (by intro j hj;have bound := cap j hj;rw [cylinder_layer] at bound;exact bound) ⟨b,bp,(log_sparse b).2 good,inside⟩
  refine ⟨C,cp,M,fun X hx => ?_⟩
  have eq : (sites X).filter (ParentCylinder cs) = (Icc 1 X).filter (fun b => S b ∧ ParentCylinder cs b) := by
    change ((Icc 1 X).filter S).filter (ParentCylinder cs) = _
    ext b;simp only [mem_filter,and_assoc]
  rw [eq]
  exact all X hx

/-- On rejection the existing executable list is exact for the original
binary-length survivor predicate, including the exceptional zero source. -/
theorem rejected_exact (cs : List (ℕ × ℕ)) (mods : ∀ c ∈ cs, 0 < c.1)
    (test : cofinalTest paperRequests cs=false) (b : ℕ) :
    b ∈ finiteParents paperRequests cs ↔ ParentCylinder cs b ∧ S b := by
  rw [log_sparse]
  exact finiteParents_of_test_false _ _ paper_strides mods test b


private theorem sites_mono {x y : ℕ} (le : x≤y) : sites x ⊆ sites y := by
  intro b hb
  obtain ⟨mem,good⟩ := mem_filter.mp hb
  obtain ⟨lo,hi⟩ := mem_Icc.mp mem
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi.trans le⟩,good⟩

private theorem sites_grow (n : ℕ) : ∃ X, n ≤ (sites X).card := by
  induction n with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨b,hb,good⟩ := sparse_cofinal x
    have bp : 0 < b := (Nat.zero_le _).trans_lt hb
    have outer : b ∈ sites b := mem_filter.mpr ⟨mem_Icc.mpr ⟨bp,le_rfl⟩,good⟩
    have outside : b ∉ sites x := fun mem => (Nat.not_le_of_lt hb) (mem_Icc.mp (mem_filter.mp mem).1).2
    have ins : insert b (sites x) ⊆ sites b := insert_subset outer (sites_mono hb.le)
    have h := card_le_card ins
    rw [card_insert_of_notMem outside] at h
    exact ⟨b,by omega⟩

/-- The same executable test decides positive relative share for ordinary cutoffs. -/
theorem cofinalTest_iff_cutoff_share (cs : List (ℕ × ℕ)) (mods : ∀ c ∈ cs, 0 < c.1) :
    cofinalTest paperRequests cs=true ↔
      ∃ K>0, ∃ X₀, ∀ X≥X₀, (sites X).card ≤ K*((sites X).filter (ParentCylinder cs)).card := by
  refine ⟨cofinalTest_cutoff_share cs mods,?_⟩
  rintro ⟨K,_,X₀,bounds⟩
  cases eq : cofinalTest paperRequests cs with
  | true => rfl
  | false =>
    let f := (finiteParents paperRequests cs).toFinset
    obtain ⟨x,hx⟩ := sites_grow (K*f.card+1)
    let X := max X₀ x
    have incl : (sites X).filter (ParentCylinder cs) ⊆ f := by
      intro b hb
      obtain ⟨hs,hc⟩ := mem_filter.mp hb
      apply List.mem_toFinset.mpr
      exact (rejected_exact cs mods eq b).2 ⟨hc,(mem_filter.mp hs).2⟩
    have upper := (bounds X (le_max_left ..)).trans (Nat.mul_le_mul_left _ (card_le_card incl))
    have lower : K*f.card+1 ≤ (sites X).card := hx.trans (card_le_card (sites_mono (le_max_right X₀ x)))
    omega

#print axioms cofinalTest_iff_cutoff_share
#print axioms cofinalTest_iff_band_share
#print axioms cofinalTest_cutoff_share
#print axioms rejected_exact
open private cofinal_finite_union from Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy

/-- Every cofinal periodic selection on the original sparse parents occupies a
positive relative fraction in all large bands and at all large cutoffs.
Taking the selection to be the uncovered residues treats finite congruence covers. -/
theorem periodic_share (M : ℕ) (mp : 0<M) (p : ℕ → Prop) (period : ∀ b, p b ↔ p (b%M))
    (co : CofinalParents (fun b => S b ∧ p b)) :
    (∃ K>0, ∃ J, ∀ L≥J, (actual L).card ≤ K*((actual L).filter p).card) ∧
    (∃ K>0, ∃ T, ∀ X≥T, (sites X).card ≤ K*((sites X).filter p).card) := by
  let W := fun a b => S b ∧ p a ∧ b%M=a
  have witness : CofinalParents (fun b => ∃ a ∈ List.range M, W a b) := by
    intro H
    obtain ⟨b,h,hs,hp⟩ := co H
    exact ⟨b,h,b%M,List.mem_range.mpr (Nat.mod_lt _ mp),hs,(period b).1 hp,rfl⟩
  obtain ⟨a,ha,hco⟩ := (cofinal_finite_union W (List.range M)).1 witness
  let cs := [(M,a)]
  have mods : ∀ c ∈ cs, 0 < c.1 := by simpa [cs] using mp
  have atom (b : ℕ) : ParentCylinder cs b ↔ b%M=a := by
    simp [ParentCylinder,Nat.ModEq,cs,Nat.mod_eq_of_lt (List.mem_range.mp ha)]
  have test : cofinalTest paperRequests cs=true := by
    apply (cofinalTest_iff _ _ paper_strides mods).2
    intro H
    obtain ⟨b,hb,hs,_,eq⟩ := hco H
    exact ⟨b,hb,(atom b).2 eq,(log_sparse b).1 hs⟩
  obtain ⟨b,_,_,pa,_⟩ := hco 0
  have incl (s : Finset ℕ) : s.filter (ParentCylinder cs) ⊆ s.filter p := by
    intro x hx
    obtain ⟨mem,hc⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem,(period x).2 ((atom x).1 hc ▸ pa)⟩
  obtain ⟨K,kp,J,band⟩ := (cofinalTest_iff_band_share cs mods).1 test
  obtain ⟨C,cp,T,cut⟩ := cofinalTest_cutoff_share cs mods test
  exact ⟨⟨K,kp,J,fun L hl => (band L hl).trans (Nat.mul_le_mul_left _ (card_le_card (incl _)))⟩,
    ⟨C,cp,T,fun X hx => (cut X hx).trans (Nat.mul_le_mul_left _ (card_le_card (incl _)))⟩⟩

#print axioms periodic_share

/-- Parents missed by every cylinder in a fixed finite cover. -/
def missed (families : List (List (ℕ × ℕ))) (b : ℕ) := ∀ cs ∈ families, ¬ ParentCylinder cs b

private theorem entry_dvd_period {cs : List (ℕ × ℕ)} {c : ℕ × ℕ} (hc : c ∈ cs) :
    c.1 ∣ cylinderModulus cs := by
  induction cs with
  | nil => simp at hc
  | cons d cs ih =>
    rcases List.mem_cons.mp hc with rfl | h
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih h) (Nat.dvd_lcm_right _ _)

private theorem missed_periodic (fs : List (List (ℕ × ℕ))) (b : ℕ) :
    missed fs b ↔ missed fs (b % cylinderModulus fs.flatten) := by
  let M := cylinderModulus fs.flatten
  have eq (cs) (hc : cs ∈ fs) : ParentCylinder cs b ↔ ParentCylinder cs (b % M) := by
    have one (c) (h : c ∈ cs) : b % M ≡ b [MOD c.1] :=
      (Nat.mod_modEq b M).of_dvd (entry_dvd_period (List.mem_flatten.mpr ⟨cs,hc,h⟩))
    exact ⟨fun hit c h => (one c h).trans (hit c h),fun hit c h => (one c h).symm.trans (hit c h)⟩
  exact ⟨fun h cs hc => fun hit => h cs hc ((eq cs hc).2 hit),
    fun h cs hc => fun hit => h cs hc ((eq cs hc).1 hit)⟩

/-- Even a subsequence on which missed parent share tends to zero forces a
finite exceptional set for a finite cover by fixed congruences. -/
theorem bounded_misses_of_small_cutoffs (fs : List (List (ℕ × ℕ)))
    (positive : ∀ cs ∈ fs, ∀ c ∈ cs, 0<c.1)
    (small : ∀ K T : ℕ, ∃ X ≥ T, K*((sites X).filter (missed fs)).card < (sites X).card) :
    ∃ B, ∀ b>B, S b → ∃ cs ∈ fs, ParentCylinder cs b := by
  by_contra! unbounded
  have co : CofinalParents (fun b => S b ∧ missed fs b) := by
    intro H
    obtain ⟨b,hb,hs,hc⟩ := unbounded H
    exact ⟨b,hb,hs,hc⟩
  have mp : 0 < cylinderModulus fs.flatten := by
    apply cylinderModulus_pos
    intro c hc
    obtain ⟨cs,hf,he⟩ := List.mem_flatten.mp hc
    exact positive cs hf c he
  obtain ⟨K,_,T,cap⟩ := (periodic_share _ mp _ (missed_periodic fs) co).2
  obtain ⟨X,hx,contra⟩ := small K T
  exact (Nat.not_lt_of_ge (cap X hx)) contra

#print axioms bounded_misses_of_small_cutoffs
end CollatzConjecture.MixedCylinderWindow

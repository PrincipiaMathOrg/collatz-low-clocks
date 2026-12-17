import Collatz.Community.Ledger.WideFinal
import Collatz.Community.Ledger.MarkMass

namespace CollatzConjecture.CellBase
open Finset ShallowTail Filter
open scoped Topology

def Transport : Prop := ∀ {N N' d e k b r : ℕ}, 11 ≤ d → d ≤ N → d ≤ e → e ≤ N' →
    b < 3^e → k % 3^11 = 1 → k % 3^d = b % 3^d → r ≤ d+5 →
    Contact N k r → ∃ k', k' % 3^e = b ∧ Contact N' k' r

open Classical in
noncomputable def level (N d L : ℕ) : Finset ℕ :=
  (range (3^d)).filter fun a => a % 3^11 = 1 ∧
    ∃ k r, k % 3^d = a ∧ r ≤ L ∧ Contact N k r

noncomputable def frac (d : ℕ) : ℝ :=
  ((level d d (d+5)).card:ℝ) / 3^(d-11)

def Bounds : Prop := ∀ {d e : ℕ}, 11 ≤ d → d ≤ e →
    frac d ≤ frac e ∧ frac e ≤ frac d + (7/9:ℝ)*theta^(d+5)

open Classical in
noncomputable def actual (occ : ℕ → ℕ → ℕ → Prop) (N d : ℕ) : ℝ :=
  (((range (3^d)).filter fun a => a % 3^11 = 1 ∧ occ N d a).card:ℝ) / 3^(d-11)

end CollatzConjecture.CellBase

/-!
# Transporting a shallow contact between Fits lifts

Cancelling the initial odd steps gives one valid projected prefix and
an ordinary tail. Only the tail's odd count is needed for the modulus.
The fee bounds the residual rise height even at the smaller level.
-/
namespace CollatzConjecture.CellTransfer
open Finset RiseShadow ShallowTail SparseCylinderFitsCount ReferenceData

variable {N N' d e k k' r : ℕ}

/-- The congruence is in the shifted target, independently of the binary level. -/
theorem extract (bound : r ≤ N+5) (h : Contact N k r) :
    ∃ w t : List Bool, Valid w ∧ t.count true = r ∧
      5308443*2^(w.count false+t.length) ≤ 4*3^r ∧
      2^(w.count false+t.length)*(972*k+68) ≡ adjust w t [MOD 3^r] := by
  obtain ⟨fit,q,j,y,mq,_,⟨rise,_,cash,hit⟩,counted⟩ := h
  change 2^q*(mq+1) = 3^q*(972*k+67+1) at rise
  obtain ⟨v,path,cnt⟩ := RiseCount.reversePath j y
  rw [hit] at path
  obtain ⟨height,hu,_⟩ := RiseCount.data fit
  have pay : 5308443*y ≤ 4*(972*k+67)+2 := by omega
  have pos := (RisePrice.fits height hu rise path pay (by omega)).1
  have fee := (RisePrice.excessPrice height hu rise path (cnt.trans counted) bound).mp pay
  obtain ⟨q',mq',x,w,t,_,rise',head,cw,front,tail,odd,dbl⟩ :=
    ReferenceCancel.cancel rise path pos
  obtain ⟨hw,base⟩ := (transfer_cleared (m := 972*k+67) head
    (by rw [cw]; exact rise')).mp front
  have ct : t.count true = r := by omega
  refine ⟨w,t,hw,ct,?_,?_⟩
  · have len : w.count false+t.length = r+v.count false := by
      have := List.count_true_add_count_false t
      omega
    rw [len]
    exact fee
  · have con := (run_shift tail).add_left (2^t.length * RiseShadow.dist w)
    rw [← Nat.mul_add, Nat.add_comm (RiseShadow.dist w), base, ← Nat.mul_assoc,
      ← pow_add, Nat.add_comm t.length, ct] at con
    exact con

/-- Every Fits lift with matching shifted target has the same excess available. -/
theorem lift (fit : Fits N' k') (bound : r ≤ N'+5)
    {w t : List Bool} (hw : Valid w) (ct : t.count true = r)
    (fee : 5308443*2^(w.count false+t.length) ≤ 4*3^r)
    (con : 2^(w.count false+t.length)*(972*k'+68) ≡ adjust w t [MOD 3^r]) :
    Contact N' k' r := by
  obtain ⟨scale,up,_⟩ := RiseCount.data fit
  rw [show 4*(N'+5)+82 = 4*N'+102 by omega] at scale
  have height : w.count true ≤ 4*N'+102 := by
    have := ShallowTail.budget ct fee
    have := ReferenceConstruct.record_height hw
    omega
  have hit : Hit N' (RiseCount.number N' k') w t := by
    unfold Hit
    rw [Nat.add_comm (4*N'+102), pow_add, Nat.mul_assoc, ← scale, ct]
    exact con
  have visit := ReferenceData.visit up scale hw height hit (by rw [ct]; exact fee)
  rw [ct] at visit
  exact ⟨fit,visit⟩

/-- Transport also holds outside the distinguished cylinder. -/
theorem same (fit : Fits N' k') (old : d ≤ N) (new : d ≤ N')
    (addr : k' ≡ k [MOD 3^d]) (cap : r ≤ d+5) (h : Contact N k r) :
    Contact N' k' r := by
  obtain ⟨w,t,hw,ct,fee,con⟩ := extract (by omega : r ≤ N+5) h
  have target := ((FitsInverseCount.target_mod_iff d k' k).mpr addr).add_right 1
  have reduced := target.of_dvd (Nat.pow_dvd_pow 3 cap)
  exact lift fit (by omega) hw ct fee ((reduced.mul_left _).trans con)

theorem transport : CellBase.Transport := by
  intro N N' d e k b r _ old de new hb _ addr cap h
  obtain ⟨k',rem,fit⟩ := PositiveCells.lift_address hb new
  have fine : k' ≡ b [MOD 3^e] := rem.trans (Nat.mod_eq_of_lt hb).symm
  have coarse : k' ≡ k [MOD 3^d] := (fine.of_dvd (Nat.pow_dvd_pow 3 de)).trans addr.symm
  exact ⟨k',rem,same fit old (de.trans new) coarse cap h⟩

/-- Recover the exact excess of an arbitrary paid contact through N+5. -/
theorem exact_contact (h : RiseProjection.AnyHeight N k) :
    ∃ r, r ≤ N+5 ∧ Contact N k r := by
  obtain ⟨fit,q,mq,j,y,hq,rise,pos,cash,hit,cap⟩ := h
  obtain ⟨v,path,cnt⟩ := RiseCount.reversePath j y
  rw [hit] at path
  obtain ⟨height,hu,_⟩ := RiseCount.data fit
  have pay : 5308443*y ≤ 4*(972*k+67)+2 := by omega
  have lt := (RisePrice.fits height hu rise path pay (by omega)).1
  exact ⟨shortcutOddCount j y-q,by omega,fit,q,j,y,mq,hq,⟨rise,pos,cash,hit⟩,by omega⟩

theorem subset (d : ℕ) : PositiveCells.cells d d ⊆ CellBase.level d d (d+5) := by
  classical
  intro a ha
  obtain ⟨ha,low,k,addr,_,paid⟩ := mem_filter.mp ha
  obtain ⟨r,cap,h⟩ := exact_contact paid
  exact mem_filter.mpr ⟨ha,low,k,r,addr,cap,h⟩

theorem lower (hd : 58 ≤ d) : (3:ℝ)^(-47:ℤ) ≤ CellBase.frac d := by
  have le := (PositiveCells.fraction hd le_rfl).trans
    (Nat.mul_le_mul_left _ (card_le_card (subset d)))
  unfold CellBase.frac
  rw [show (-47:ℤ) = -(47:ℕ) by norm_num, zpow_neg, zpow_natCast,
    inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm _ ((3:ℝ)^47)]
  exact_mod_cast le

#print axioms same
#print axioms transport
#print axioms lower
end CollatzConjecture.CellTransfer

/-!
# Refinement and convergence of occupied cylinder fractions

At a fixed admissible excess cutoff an occupied address refines into
all of its descendants. Raising the cutoff can therefore change the
normalized count only through addresses in the shallow tail.
-/
namespace CollatzConjecture.CellMonotone

open Finset Filter CellBase ShallowTail
open scoped Topology

theorem mem_level {N d L a : ℕ} :
    a ∈ level N d L ↔ a < 3^d ∧ a % 3^11 = 1 ∧
      ∃ k r, k % 3^d = a ∧ r ≤ L ∧ Contact N k r := by
  classical
  change a ∈ ((range (3^d)).filter fun b => b % 3^11 = 1 ∧
    ∃ k r, k % 3^d = b ∧ r ≤ L ∧ Contact N k r) ↔ _
  rw [mem_filter, mem_range]

/-- The low digits determine membership at all higher depths and
at all allowed ambient levels, provided the cutoff stays fixed. -/
theorem refinement_iff (tr : Transport) {N N' d e L b : ℕ}
    (hd : 11 ≤ d) (hn : d ≤ N) (de : d ≤ e) (he : e ≤ N') (cap : L ≤ d+5) :
    b ∈ level N' e L ↔ b < 3^e ∧ b % 3^d ∈ level N d L := by
  rw [mem_level, mem_level]
  have mod₁ := Nat.pow_dvd_pow 3 hd
  have mod₂ := Nat.pow_dvd_pow 3 de
  constructor
  · rintro ⟨lt,cyl,k,r,addr,lo,ok⟩
    have kc : k % 3^11 = 1 := by
      rw [← Nat.mod_mod_of_dvd k (mod₁.trans mod₂), addr, cyl]
    have low : k % 3^d = b % 3^d % 3^d := by
      rw [Nat.mod_mod, ← Nat.mod_mod_of_dvd k mod₂, addr]
    obtain ⟨k',eq,hit⟩ := tr hd (de.trans he) le_rfl hn
      (Nat.mod_lt b (by positivity)) kc low (lo.trans cap) ok
    exact ⟨lt,Nat.mod_lt _ (by positivity),(Nat.mod_mod_of_dvd b mod₁).trans cyl,k',r,eq,lo,hit⟩
  · rintro ⟨lt,_,cyl,k,r,addr,lo,ok⟩
    have kc : k % 3^11 = 1 := by
      rw [← Nat.mod_mod_of_dvd k mod₁, addr, cyl]
    obtain ⟨k',eq,hit⟩ := tr hd hn de he lt kc addr (lo.trans cap) ok
    exact ⟨lt,(Nat.mod_mod_of_dvd b mod₁).symm.trans cyl,k',r,eq,lo,hit⟩

/-- Every occupied address has exactly three descendants per extra trit. -/
theorem refinement (tr : Transport) {N N' d e L : ℕ}
    (hd : 11 ≤ d) (hn : d ≤ N) (de : d ≤ e) (he : e ≤ N') (cap : L ≤ d+5) :
    (level N' e L).card = (level N d L).card * 3^(e-d) := by
  have prod : (level N' e L).card =
      (level N d L ×ˢ range (3^(e-d))).card := by
    apply card_bij (fun b _ => (b % 3^d, b / 3^d))
    · intro b hb
      obtain ⟨lt,low⟩ := (refinement_iff tr hd hn de he cap).mp hb
      refine mem_product.mpr ⟨low,mem_range.mpr ?_⟩
      change b / 3^d < 3^(e-d)
      rwa [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel de]
    · intro b _ c _ same
      have mod : b % 3^d = c % 3^d := congrArg Prod.fst same
      have div : b / 3^d = c / 3^d := congrArg Prod.snd same
      rw [← Nat.mod_add_div b (3^d),mod,div,Nat.mod_add_div]
    · rintro ⟨a,i⟩ ha
      obtain ⟨mem,hi⟩ := mem_product.mp ha
      have lt : a < 3^d := (mem_level.mp mem).1
      have upper : a + 3^d*i < 3^e := by
        have h := Nat.mul_le_mul_left (3^d) (Nat.succ_le_of_lt (mem_range.mp hi))
        change 3^d*(i+1) ≤ 3^d*3^(e-d) at h
        rw [← pow_add, Nat.add_sub_of_le de, Nat.mul_succ] at h
        omega
      have rem : (a + 3^d*i) % 3^d = a := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
      refine ⟨a + 3^d*i,(refinement_iff tr hd hn de he cap).mpr
        ⟨upper,by rw [rem]; exact mem⟩,?_⟩
      exact Prod.ext rem (by
        change (a+3^d*i) / 3^d = i
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt lt, Nat.zero_add])
  rwa [card_product,card_range] at prod

theorem normalized (tr : Transport) {N d e : ℕ}
    (hd : 11 ≤ d) (de : d ≤ e) (he : e ≤ N) :
    ((level N e (d+5)).card:ℝ) / 3^(e-11) = frac d := by
  rw [refinement tr hd (le_refl d) de he le_rfl, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      show e-11 = d-11+(e-d) by omega, pow_add]
  exact mul_div_mul_right _ _ (by positivity)

theorem bounds (tr : CellBase.Transport) : CellBase.Bounds := by
  classical
  intro d e hd de
  let small := level e e (d+5)
  let full := level e e (e+5)
  have sub : small ⊆ full := by
    intro a ha
    obtain ⟨lt,cyl,k,r,eq,lo,ok⟩ := mem_level.mp ha
    exact mem_level.mpr ⟨lt,cyl,k,r,eq,by omega,ok⟩
  have upper := addresses (N := e) (d := e) (L := d+5) (U := full \ small) le_rfl (by
    intro a ha
    obtain ⟨h,ne⟩ := mem_sdiff.mp ha
    obtain ⟨lt,cyl,k,r,eq,hi,ok⟩ := mem_level.mp h
    refine ⟨k,r,eq,lt_of_not_ge ?_,hi,ok⟩
    intro lo
    exact ne (mem_level.mpr ⟨lt,cyl,k,r,eq,lo,ok⟩))
  have diff : ((full \ small).card:ℝ) / 3^(e-11) ≤ (7/9:ℝ)*theta^(d+5) := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 3^(e-11))).mpr
    refine upper.trans_eq ?_
    rw [show e+5 = e-11+16 by omega, pow_add]
    ring
  have old : (small.card:ℝ)/3^(e-11) = frac d := normalized tr hd de le_rfl
  have eq : frac e = ((full \ small).card:ℝ) / 3^(e-11) + frac d := by
    rw [← old, ← add_div, ← Nat.cast_add, card_sdiff_add_card_eq_card sub]
    rfl
  rw [eq]
  exact ⟨le_add_of_nonneg_left (by positivity), (add_le_add_left diff _).trans_eq (add_comm _ _)⟩

/-- The interval supplied by each finite depth also encloses the limit. -/
theorem limit_of_bounds (h : CellBase.Bounds) :
    ∃ D : ℝ, Tendsto CellBase.frac atTop (𝓝 D) ∧
      ∀ d : ℕ, 11 ≤ d → CellBase.frac d ≤ D ∧
        D ≤ CellBase.frac d + (7/9:ℝ)*ShallowTail.theta^(d+5) := by
  let S := frac '' Set.Ici 11
  have mem (d : ℕ) (hd : 11 ≤ d) : frac d ∈ S := ⟨d,hd,rfl⟩
  have ne : S.Nonempty := ⟨_,mem 11 le_rfl⟩
  have pos := theta_pos
  have cap (d : ℕ) (hd : 11 ≤ d) : ∀ x ∈ S, x ≤ frac d + (7/9:ℝ)*theta^(d+5) := by
    rintro _ ⟨e,he,rfl⟩
    rcases le_total d e with de | ed
    · exact (h hd de).2
    · exact (h he ed).1.trans (le_add_of_nonneg_right (by positivity))
  have bounded : BddAbove S := ⟨_,cap 11 le_rfl⟩
  have enclosed (d : ℕ) (hd : 11 ≤ d) :
      frac d ≤ sSup S ∧ sSup S ≤ frac d + (7/9:ℝ)*theta^(d+5) :=
    ⟨le_csSup bounded (mem d hd),csSup_le ne (cap d hd)⟩
  refine ⟨sSup S,?_,enclosed⟩
  have decay : Tendsto (fun n : ℕ => (7/9:ℝ)*theta^(n+5)) atTop (𝓝 0) := by
    have h' := (tendsto_pow_atTop_nhds_zero_of_lt_one pos.le theta_lt).comp (tendsto_add_atTop_nat 5)
    simpa using h'.const_mul (7/9:ℝ)
  have lower := tendsto_const_nhds (x := sSup S) |>.sub decay
  rw [sub_zero] at lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 11] with d hd
    exact sub_le_iff_le_add.mpr (enclosed d hd).2
  · filter_upwards [eventually_ge_atTop 11] with d hd
    exact (enclosed d hd).1

theorem convergence (tr : CellBase.Transport) :
    ∃ D : ℝ, Tendsto CellBase.frac atTop (𝓝 D) ∧
      ∀ d : ℕ, 11 ≤ d → CellBase.frac d ≤ D ∧
        D ≤ CellBase.frac d + (7/9:ℝ)*ShallowTail.theta^(d+5) :=
  limit_of_bounds (bounds tr)

#print axioms refinement
#print axioms bounds
#print axioms convergence
end CollatzConjecture.CellMonotone

/-!
# Occupancy compared with the finite fraction through excess d+5

Intermediate contacts are counted at full depth before projection.
Each remaining address is the image of a supported positive lift.
-/
namespace CollatzConjecture.CellCompare
open CellBase ShallowTail WideData Finset SparseCylinderFitsCount

variable {N N' d a k r : ℕ}

private theorem transfer (tr : Transport) (hd : 11 ≤ d) (hn : d ≤ N) (hn' : d ≤ N')
    (ha : a < 3^d) (cyl : a % 3^11 = 1) (addr : k % 3^d = a)
    (hr : r ≤ d+5) (hit : Contact N k r) :
    ∃ k', k' % 3^d = a ∧ Contact N' k' r := by
  have base : k % 3^11 = 1 := by
    rw [← cyl, ← addr, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 hd)]
  exact tr hd hn le_rfl hn' ha base (by rw [addr, Nat.mod_eq_of_lt ha]) hr hit

private theorem contact (p : RiseProjection.AnyHeight N k) :
    ∃ r ≤ N+5, Contact N k r := by
  obtain ⟨fit,q,mq,j,y,hq,rise,pos,cash,hit,limit⟩ := p
  obtain ⟨w,path,cnt⟩ := RiseCount.reversePath j y
  rw [hit] at path
  obtain ⟨height,hu,_⟩ := RiseCount.data fit
  have more := (RisePrice.fits height hu rise path (by omega) (by omega)).1
  exact ⟨shortcutOddCount j y-q, by omega, fit,q,j,y,mq,hq,
    ⟨rise,pos,cash,hit⟩,by omega⟩

private theorem middle_bound (hd : 11 ≤ d) (hn : d ≤ N) (W : Finset ℕ)
    (paid : ∀ b ∈ W, ∃ k r, k % 3^N = b ∧ d+5 < r ∧ r ≤ N+5 ∧ Contact N k r) :
    (W.card:ℝ)/3^(d-11) ≤ (7/9:ℝ)*3^(N-d)*theta^(d+5) := by
  refine (div_le_div_of_nonneg_right (addresses le_rfl paid)
    (show 0 ≤ (3:ℝ)^(d-11) by positivity)).trans_eq ?_
  apply (div_eq_iff (by positivity)).mpr
  rw [show N+5=N-d+16+(d-11) by omega, pow_add, pow_add _ _ 16]
  ring

private theorem compare {occ : ℕ → ℕ → ℕ → Prop} {C E : ℝ}
    (tr : Transport) (hd : 11 ≤ d) (hn : d ≤ N)
    (admits : ∀ a k r, k % 3^d = a → r ≤ d+5 → Contact N k r → occ N d a)
    (cases : ∀ a, occ N d a → ∃ k, k % 3^d = a ∧ Fits N k ∧
      (RiseProjection.AnyHeight N k ∨ Supported C (N+5) (RiseCount.number N k)))
    (large : ∀ V : Finset ℕ, (∀ u ∈ V, Supported C (N+5) u) →
      (V.card:ℝ)/3^(d-11) ≤ E) :
    frac d ≤ actual occ N d ∧
      actual occ N d ≤ frac d + (7/9:ℝ)*3^(N-d)*theta^(d+5) + E := by
  classical
  let U := (range (3^d)).filter fun a => a % 3^11 = 1 ∧ occ N d a
  have sub : level d d (d+5) ⊆ U := by
    intro a ha
    obtain ⟨rng,cyl,k,r,addr,hr,hit⟩ := mem_filter.mp ha
    obtain ⟨k',adr,p⟩ := transfer tr hd le_rfl hn (mem_range.mp rng) cyl addr hr hit
    exact mem_filter.mpr ⟨rng,cyl,admits a k' r adr hr p⟩
  change frac d ≤ (U.card:ℝ)/3^(d-11) ∧ (U.card:ℝ)/3^(d-11) ≤ _
  refine ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (by positivity),?_⟩
  let W := (range (3^N)).filter fun b =>
    ∃ k r, k % 3^N = b ∧ d+5 < r ∧ r ≤ N+5 ∧ Contact N k r
  let V := (range (3^(N+5))).filter (Supported C (N+5))
  let address := fun u : ℕ => ((2^(4*(N+5)+82)*u-68)/972)%3^d
  have cover : U ⊆ level d d (d+5) ∪ W.image (fun b => b % 3^d) ∪ V.image address := by
    intro a ha
    obtain ⟨rng,cyl,paid⟩ := mem_filter.mp ha
    obtain ⟨k,addr,fit,h⟩ := cases a paid
    rcases h with low | high
    · apply mem_union_left
      obtain ⟨r,hr,p⟩ := contact low
      rcases le_or_gt r (d+5) with small | mid
      · obtain ⟨k',adr,p'⟩ := transfer tr hd hn le_rfl (mem_range.mp rng) cyl addr small p
        exact mem_union_left _ (mem_filter.mpr ⟨rng,cyl,k',r,adr,small,p'⟩)
      · refine mem_union_right _ (mem_image.mpr ⟨k%3^N,
          mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),k,r,rfl,mid,hr,p⟩,?_⟩)
        exact (Nat.mod_mod_of_dvd k (Nat.pow_dvd_pow 3 hn)).trans addr
    · refine mem_union_right _ (mem_image.mpr ⟨RiseCount.number N k,
        mem_filter.mpr ⟨mem_range.mpr high.2.1,high⟩,?_⟩)
      unfold address
      rw [← (RiseCount.data fit).1, show (972*k+67+1-68)/972 = k by omega, addr]
  have count : U.card ≤ (level d d (d+5)).card + W.card + V.card :=
    (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)) card_image_le))
  have real : (U.card:ℝ) ≤ (level d d (d+5)).card + (W.card:ℝ) + V.card := by
    exact_mod_cast count
  refine (div_le_div_of_nonneg_right real (show 0 ≤ (3:ℝ)^(d-11) by positivity)).trans ?_
  rw [add_div, add_div]
  exact add_le_add (add_le_add le_rfl (middle_bound hd hn W fun _ h => (mem_filter.mp h).2))
    (large V fun _ h => (mem_filter.mp h).2)

theorem wide (tr : Transport) (hd : 11 ≤ d) (hn : d ≤ N) :
    frac d ≤ actual WideCells.Occupied N d ∧
    actual WideCells.Occupied N d ≤ frac d + (7/9:ℝ)*3^(N-d)*theta^(d+5) +
      100*3^16*(3*((N+5:ℕ):ℝ)+1)^9*(3:ℝ)^(0.999996*((N+5:ℕ):ℝ)-((d+5:ℕ):ℝ)) := by
  apply compare (C := 1.35) tr hd hn
  · rintro a k r addr hr ⟨fit,q,j,y,mq,hq,⟨rise,pos,cash,hit⟩,cnt⟩
    exact ⟨k,addr,fit,q,mq,j,y,hq,rise,pos,cash,hit,by omega⟩
  · rintro a ⟨k,addr,p⟩
    exact ⟨k,addr,p.1,WideCells.split p⟩
  · intro V h
    refine (div_le_div_of_nonneg_right (WideAll.at_135 h)
      (show 0 ≤ (3:ℝ)^(d-11) by positivity)).trans_eq ?_
    rw [Real.rpow_sub (by norm_num : (0:ℝ) < 3), Real.rpow_natCast,
      show (3:ℝ)^(d+5) = 3^(d-11)*3^16 by rw [← pow_add,show d-11+16=d+5 by omega]]
    field_simp

theorem moving (tr : Transport) (hd : 11 ≤ d) (hn : d ≤ N)
    (large : 10000000000 ≤ N+5) :
    frac d ≤ actual MovingCap.Occupied N d ∧
    actual MovingCap.Occupied N d ≤ frac d + (7/9:ℝ)*3^(N-d)*theta^(d+5) +
      100*3^16*(3:ℝ)^(N-d)/(3*((N+5:ℕ):ℝ)+1)^4 := by
  apply compare (C := MovingCap.cap (N+5)) tr hd hn
  · rintro a k r addr hr ⟨fit,q,j,y,mq,hq,⟨rise,pos,cash,hit⟩,cnt⟩
    refine ⟨k,addr,fit,q,mq,j,y,hq,rise,pos,cash,hit,?_⟩
    rw [cnt, Nat.add_sub_cancel_left]
    refine le_trans (Nat.cast_le.mpr (show r ≤ N+5 by omega)) ?_
    exact le_mul_of_one_le_left (by positivity) (by linarith only [MovingCap.above_135 large])
  · rintro a ⟨k,addr,p⟩
    exact ⟨k,addr,p.1,MovingCap.split p⟩
  · intro V h
    refine (div_le_div_of_nonneg_right (MovingCap.high (by omega) h)
      (show 0 ≤ (3:ℝ)^(d-11) by positivity)).trans_eq ?_
    rw [show (3:ℝ)^(N+5) = 3^(N-d)*3^16*3^(d-11) by
      rw [← pow_add,← pow_add,show N-d+16+(d-11)=N+5 by omega]]
    field_simp

#print axioms wide
#print axioms moving
end CollatzConjecture.CellCompare

/-!
# A uniform upper bound from shallow contacts alone

At depth d the cutoff in the defining fraction is exactly the projected
depth d+5. Every affordable tail can be charged at a stopping prefix, so
there is no term for paths with more odd letters than available trits.
-/
namespace CollatzConjecture.CellUpper

open Finset Filter CellBase ShallowTail RiseStopMass
open scoped Topology

private theorem geometric (n : ℕ) : ∑ a ∈ range n, (1/2:ℝ)^a ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ', ← Finset.mul_sum, pow_zero]
    linarith

/-- An address may have several witnesses. The cover charges every
possible pre-tail double count, then sums a geometric series. -/
theorem shallow {l : ℕ} {U : Finset ℕ}
    (paid : ∀ u ∈ U, ∃ r ≤ l, Paid l r u) :
    (U.card:ℝ) ≤ (32/5308443^2:ℝ)*3^l := by
  classical
  let R := fun a => Ext l a (2*l) []
  let F := fun a => U.filter (R a)
  have cover : U ⊆ (range (2*l+1)).biUnion F := by
    intro u hu
    obtain ⟨r,le,a,d,t,hd,hw,cnt,fee⟩ := paid u hu
    have len : a+t.length ≤ 2*l := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      rw [pow_mul]
      have sm : 2^(a+t.length) ≤ 3^r := by omega
      exact sm.trans ((Nat.pow_le_pow_right (by decide) le).trans
        (Nat.pow_le_pow_left (by decide) _))
    have ok : R a u := by
      refine ⟨t,by omega,by simpa [cnt] using le,?_,d,hd,hw⟩
      change 5308443*2^(a+t.length) ≤ 4*3^t.count true
      rwa [cnt]
    exact mem_biUnion.mpr ⟨a,mem_range.mpr (by omega),mem_filter.mpr ⟨hu,ok⟩⟩
  have bound : U.card ≤ ∑ a ∈ range (2*l+1), (F a).card :=
    (card_le_card cover).trans card_biUnion_le
  calc
    _ ≤ ∑ a ∈ range (2*l+1), ((F a).card:ℝ) := by exact_mod_cast bound
    _ ≤ ∑ a ∈ range (2*l+1), mass l a [] := sum_le_sum fun a _ =>
      paths (n := 2*l) (U := F a) (fun u h => (mem_filter.mp h).2)
    _ ≤ _ := by
      simp only [mass,List.count_nil,List.length_nil,pow_zero,mul_one,div_one,← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (geometric _) (by positivity)).trans_eq (by ring)

/-- One payment per address gives the estimate at each depth d ≥ 11. -/
theorem finite {d : ℕ} (hd : 11 ≤ d) :
    CellBase.frac d ≤ (32*3^16/5308443^2:ℝ) := by
  classical
  let U := level d d (d+5)
  have seen : ∀ b ∈ U, ∃ k r, k % 3^d = b ∧ r ≤ d+5 ∧ Contact d k r := by
    intro b hb
    change b ∈ ((range (3^d)).filter fun a => a % 3^11 = 1 ∧
      ∃ k r, k % 3^d = a ∧ r ≤ d+5 ∧ Contact d k r) at hb
    exact (mem_filter.mp hb).2.2
  choose! k r addr le hit using seen
  let f (a : ℕ) := (972*k a+68) % 3^(d+5)
  have inj : Set.InjOn f (↑U) := by
    intro a ha b hb eq
    have ht : 972*k a+67 ≡ 972*k b+67 [MOD 3^(d+5)] :=
      Nat.ModEq.add_right_cancel' 1 eq
    have hk := (FitsInverseCount.target_mod_iff d (k a) (k b)).mp ht
    unfold Nat.ModEq at hk
    rwa [addr a ha,addr b hb] at hk
  have h := shallow (l := d+5) (U := U.image f) (by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact ⟨r a,le a ha,project _ (le a ha) (hit a ha)⟩)
  rw [card_image_of_injOn inj] at h
  change (U.card:ℝ) / 3^(d-11) ≤ _
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 3^(d-11))).mpr
  refine h.trans_eq ?_
  rw [show d+5 = d-11+16 by omega,pow_add]
  ring

theorem upper {D : ℝ} (lim : Tendsto CellBase.frac atTop (𝓝 D)) :
    D ≤ (32*3^16/5308443^2:ℝ) := by
  apply le_of_tendsto lim
  filter_upwards [eventually_ge_atTop 11] with d hd
  exact finite hd

#print axioms shallow
#print axioms finite
#print axioms upper
end CollatzConjecture.CellUpper

/-!
# The fixed 1.35 cap at depths within one part per million of full
-/
namespace CollatzConjecture.CellWide
open Filter Real CellBase ShallowTail
open scoped Topology
noncomputable section

def a : ℝ := 3^(0.000002:ℝ)*(21/22)
def b : ℝ := 3^(-0.000003:ℝ)

private theorem a_lt : a < 1 := by
  apply (log_lt_log_iff (show 0 < a by unfold a; positivity) (by norm_num)).mp
  rw [a, log_mul (by positivity) (by norm_num), log_rpow (by norm_num),log_one]
  linarith only [log_three_lt_d9, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<21/22)]

private theorem b_lt : b < 1 :=
  rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

private theorem growth : Tendsto (fun n : ℕ => n+5) atTop atTop := by
  apply tendsto_atTop.2
  intro C
  filter_upwards [eventually_ge_atTop C] with n hn
  omega

theorem low {N d : ℕ} (hn : d ≤ N) (dep : 999999*(N+5) ≤ 1000000*(d+5)) :
    (7/9:ℝ)*3^(N-d)*theta^(d+5) ≤ (7/9:ℝ)*a^(N+5) := by
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have G : (3:ℝ)^(N-d) * 3^(N-d) ≤ ((3:ℝ)^(0.000002:ℝ))^(N+5) := by
    rw [← pow_add, ← rpow_mul_natCast (by norm_num), ← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    have h : 1000000*(N-d+(N-d)) ≤ 2*(N+5) := by omega
    have h' : (1000000:ℝ)*↑(N-d+(N-d)) ≤ 2*↑(N+5) := by exact_mod_cast h
    linarith only [h']
  have price : theta^(d+5) ≤ (3:ℝ)^(N-d)*(21/22)^(N+5) := by
    have e : N+5 = N-d+(d+5) := by omega
    rw [e,pow_add (21/22:ℝ) (N-d), ← mul_assoc, ← mul_pow]
    exact (pow_le_pow_left₀ theta_pos.le theta_le _).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  rw [a, mul_pow]
  exact (mul_le_mul_of_nonneg_left price (by positivity : (0:ℝ) ≤ 3^(N-d))).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right G (by positivity))

theorem high {N d : ℕ} (dep : 999999*(N+5) ≤ 1000000*(d+5)) :
    100*3^16*(3*((N+5:ℕ):ℝ)+1)^9*(3:ℝ)^(0.999996*((N+5:ℕ):ℝ)-((d+5:ℕ):ℝ)) ≤
      (100*3^16*4^9:ℝ)*(((N+5:ℕ):ℝ)^9*b^(N+5)) := by
  have dep' : (999999:ℝ)*((N+5:ℕ):ℝ) ≤ 1000000*((d+5:ℕ):ℝ) := by exact_mod_cast dep
  have hs : 3*((N+5:ℕ):ℝ)+1 ≤ 4*((N+5:ℕ):ℝ) := by push_cast; linarith
  have h := pow_le_pow_left₀ (by positivity) hs 9
  rw [mul_pow] at h
  have exp : (3:ℝ)^(0.999996*((N+5:ℕ):ℝ)-((d+5:ℕ):ℝ)) ≤ b^(N+5) := by
    rw [b, ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)]
    exact rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) (by linarith only [dep'])
  calc
    _ ≤ (100*3^16:ℝ)*(4^9*((N+5:ℕ):ℝ)^9)*b^(N+5) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 100*3^16))
        exp (by positivity) (by positivity)
    _ = _ := by simp only [mul_assoc]

theorem main {d : ℕ → ℕ} {D : ℝ} (lim : Tendsto frac atTop (𝓝 D))
    (depth : ∀ᶠ n : ℕ in atTop, 11 ≤ d n ∧ d n ≤ n ∧
      999999*(n+5) ≤ 1000000*(d n+5)) :
    Tendsto (fun n => actual WideCells.Occupied n (d n)) atTop (𝓝 D) := by
  have dn : Tendsto d atTop atTop := by
    apply tendsto_atTop.2
    intro C
    filter_upwards [depth,eventually_ge_atTop (2*C+10)] with n h hn
    omega
  have da : Tendsto (fun n : ℕ => (7/9:ℝ)*a^(n+5)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by unfold a; positivity) a_lt).comp growth).const_mul (7/9:ℝ)
  have db : Tendsto (fun n : ℕ => (100*3^16*4^9:ℝ)*(((n+5:ℕ):ℝ)^9*b^(n+5))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      ((tendsto_pow_const_mul_const_pow_of_lt_one 9 (by unfold b; positivity) b_lt).comp growth).const_mul
        (100*3^16*4^9:ℝ)
  have ub := ((lim.comp dn).add da).add db
  rw [add_zero,add_zero] at ub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim.comp dn) ub ?_ ?_
  · filter_upwards [depth] with n h
    exact (CellCompare.wide CellTransfer.transport h.1 h.2.1).1
  · filter_upwards [depth] with n h
    exact (CellCompare.wide CellTransfer.transport h.1 h.2.1).2.trans
      (add_le_add (add_le_add le_rfl (low h.2.1 h.2.2)) (high h.2.2))

#print axioms main
end
end CollatzConjecture.CellWide

/-!
# The moving-cap fraction converges at almost full depth

Each missing trit costs at most three in the projection and at most
three when shifting the geometric error back to the full exponent.
-/
namespace CollatzConjecture.CellMoving
open CellBase ShallowTail Filter
open scoped Topology

private theorem decay (p : ℕ) :
    Tendsto (fun n : ℕ => ((n+5:ℕ):ℝ)^p * theta^(n+5)) atTop (𝓝 0) :=
  (tendsto_pow_const_mul_const_pow_of_lt_one p theta_pos.le theta_lt).comp
    (tendsto_add_atTop_nat 5)

variable {n a : ℕ}

theorem shift (ha : a ≤ n) :
    theta^(a+5) ≤ (3:ℝ)^(n-a) * theta^(n+5) := by
  have t : 1 ≤ 3*theta := by
    unfold theta
    linarith only [Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 3)
      (by norm_num : (0:ℝ) ≤ 10/17)]
  calc
    _ ≤ (3*theta)^(n-a) * theta^(a+5) :=
      le_mul_of_one_le_left (pow_nonneg theta_pos.le _) (one_le_pow₀ t)
    _ = _ := by rw [mul_pow, mul_assoc, ← pow_add, show n-a+(a+5) = n+5 by omega]

theorem projection (ha : a ≤ n) (room : 3^(n-a) ≤ (n+5)^2) :
    (7/9:ℝ)*3^(n-a)*theta^(a+5) ≤ (7/9:ℝ)*(((n+5:ℕ):ℝ)^4 * theta^(n+5)) := by
  have cost : (3:ℝ)^(n-a) ≤ ((n+5:ℕ):ℝ)^2 := by exact_mod_cast room
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ (3:ℝ)^(n-a) * ((3:ℝ)^(n-a) * theta^(n+5)) :=
      mul_le_mul_of_nonneg_left (shift ha) (by positivity)
    _ = ((3:ℝ)^(n-a))^2 * theta^(n+5) := by rw [sq, mul_assoc]
    _ ≤ (((n+5:ℕ):ℝ)^2)^2 * theta^(n+5) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) cost _) (pow_nonneg theta_pos.le _)
    _ = _ := by rw [← pow_mul]

theorem residual (room : 3^(n-a) ≤ (n+5)^2) :
    100*3^16*(3:ℝ)^(n-a)/(3*((n+5:ℕ):ℝ)+1)^4 ≤ 100*3^16/((n+5:ℕ):ℝ)^2 := by
  have cost : (3:ℝ)^(n-a) ≤ ((n+5:ℕ):ℝ)^2 := by exact_mod_cast room
  have pos : 0 < ((n+5:ℕ):ℝ) := by positivity
  calc
    _ ≤ 100*3^16*((n+5:ℕ):ℝ)^2 / ((n+5:ℕ):ℝ)^4 :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left cost (by positivity))
        (by positivity) (pow_le_pow_left₀ pos.le (by linarith) _)
    _ = _ := by field_simp

variable {d : ℕ → ℕ}

theorem growth (depth : ∀ᶠ n : ℕ in atTop, 11 ≤ d n ∧ d n ≤ n ∧ 3^(n-d n) ≤ (n+5)^2) :
    Tendsto d atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have small := (decay 2).eventually_lt_const (pow_pos theta_pos (b+5))
  filter_upwards [depth, small] with n h tiny
  have cost : (3:ℝ)^(n-d n) ≤ ((n+5:ℕ):ℝ)^2 := by exact_mod_cast h.2.2
  by_contra! below
  apply tiny.not_ge
  calc
    _ ≤ theta^(d n+5) := pow_le_pow_of_le_one theta_pos.le theta_lt.le (by omega)
    _ ≤ (3:ℝ)^(n-d n)*theta^(n+5) := shift h.2.1
    _ ≤ _ := mul_le_mul_of_nonneg_right cost (pow_nonneg theta_pos.le _)

theorem main {g : ℕ → ℝ} {D : ℝ} (lim : Tendsto frac atTop (𝓝 D))
    (depth : ∀ᶠ n : ℕ in atTop, 11 ≤ d n ∧ d n ≤ n ∧ 3^(n-d n) ≤ (n+5)^2)
    (bound : ∀ᶠ n : ℕ in atTop, frac (d n) ≤ g n ∧
      g n ≤ frac (d n) + (7/9:ℝ)*3^(n-d n)*theta^(d n+5) +
        100*3^16*(3:ℝ)^(n-d n)/(3*((n+5:ℕ):ℝ)+1)^4) :
    Tendsto g atTop (𝓝 D) := by
  have lower := lim.comp (growth depth)
  have geom := (decay 4).const_mul (7/9:ℝ)
  have rise : Tendsto (fun n : ℕ => ((n+5:ℕ):ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 5))
  have inv : Tendsto (fun n : ℕ => (100*3^16:ℝ)/((n+5:ℕ):ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop rise
  have upper := (lower.add geom).add inv
  rw [mul_zero, add_zero, add_zero] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper (bound.mono fun _ h => h.1) ?_
  filter_upwards [depth, bound] with n h hb
  exact hb.2.trans (add_le_add (add_le_add_right (projection h.2.1 h.2.2) _) (residual h.2.2))

#print axioms growth
#print axioms main
end CollatzConjecture.CellMoving

/-!
# A common positive limiting fraction of occupied cells

At every depth d the fraction considers only residues of k congruent
to 1 modulo 3^11. The excess through d+5 gives the increasing finite
approximations. The two larger caps yield the same limit.
-/
namespace CollatzConjecture.CommonLimit
open Filter CellBase ShallowTail
open scoped Topology

theorem occupancy : ∃ D : ℝ,
    (3:ℝ)^(-47:ℤ) ≤ D ∧ D ≤ (32*3^16/5308443^2:ℝ) ∧
    Tendsto frac atTop (𝓝 D) ∧
    (∀ d : ℕ, 11 ≤ d → frac d ≤ D ∧ D ≤ frac d + (7/9:ℝ)*theta^(d+5)) ∧
    (∀ d : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, 11 ≤ d n ∧ d n ≤ n ∧
       999999*(n+5) ≤ 1000000*(d n+5)) →
       Tendsto (fun n => actual WideCells.Occupied n (d n)) atTop (𝓝 D)) ∧
    (∀ d : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, 11 ≤ d n ∧ d n ≤ n ∧
       3^(n-d n) ≤ (n+5)^2) →
       Tendsto (fun n => actual MovingCap.Occupied n (d n)) atTop (𝓝 D)) := by
  obtain ⟨D,lim,rate⟩ := CellMonotone.convergence CellTransfer.transport
  have pos := (CellTransfer.lower (d:=58) le_rfl).trans (rate 58 (by decide)).1
  refine ⟨D,pos,CellUpper.upper lim,lim,rate,fun _ h => CellWide.main lim h,?_⟩
  intro d depth
  apply CellMoving.main lim depth
  filter_upwards [depth,eventually_ge_atTop 10000000000] with N h large
  exact CellCompare.moving CellTransfer.transport h.1 h.2.1 (by omega)

#print axioms occupancy
end CollatzConjecture.CommonLimit

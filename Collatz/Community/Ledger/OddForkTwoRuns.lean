import Collatz.Community.Ledger.OddForkTally

/- Beyond the starts with 35 initial odd steps. On the original side
   put one halving between two odd runs. On the visitor side take the
   split construction. No enumeration of forward trajectories is used. -/
namespace CollatzConjecture.OddForkTwoRuns
open Function OddForkSplit OddForkConstruction OddForkFour
set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem enough {a : ℕ} (ha : 2≤a) : 2^(a+1)<3^a := by
  induction a,ha using Nat.le_induction with
  | base => decide
  | succ a _ ih => rw [pow_succ _ (a+1),pow_succ 3]; omega

/-- If the start takes a odd steps, one even step, then b more odd
    steps, the two odd runs pay for a forward horizon L. -/
theorem two_runs {a b L v n : ℕ} (ha : 2≤a) (hn : n+1=2^a*v)
    (hb : 2^(b+1) ∣ 3^a*v+1) (hg : 2^L<3^(a+b)) :
    (∀ i, 0 < i → i ≤ L → n < shortcutStep^[i] n) ∧ ¬2^(a+1) ∣ n+1 := by
  have hv : 0<v := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have he := shortcutIterate_two_pow_mul_sub_one_add_one a hv
  rw [← hn,Nat.add_sub_cancel] at he
  have h0 := odd_run (show 2^a ∣ n+1 from ⟨v,hn⟩)
  obtain ⟨w,hw⟩ := hb
  rw [pow_succ',mul_assoc] at hw
  let y := shortcutStep^[a+1] n
  have hy : y+1=2^b*w := by
    unfold y
    rw [iterate_succ_apply',show shortcutStep^[a] n=2*(2^b*w-1) by omega,shortcutStep_two_mul]
    omega
  have h1 := odd_run (show 2^b ∣ y+1 from ⟨w,hy⟩)
  have hy0 : n<y := survives h0 (enough ha) (by omega) le_rfl
  constructor
  · intro i hi hil
    by_cases hle : i≤a+1
    · exact survives h0 (enough ha) hi hle
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ i by omega)
    by_cases hsmall : k≤b
    · rw [hk,add_comm,iterate_add_apply]
      exact hy0.trans (survives h1 (Nat.pow_lt_pow_left (by decide : 2<3) (by omega))
        (by omega) hsmall)
    have hlo : 3^a*n ≤ 2^(a+1)*y := by
      have hpa := enough ha
      have hty : 2^(a+1)*(y+1)=3^a*(n+1)+2^a := by
        rw [hy,pow_succ,mul_assoc,← hw,hn]; ring
      rw [mul_add,mul_one,mul_add (3^a),mul_one] at hty
      linarith only [hty,hpa,Nat.zero_le (2^a)]
    have hhi : 3^b*y ≤ 2^b*shortcutStep^[b] y := by
      have hb' := shortcutIterate_add_one_of_allOdd h1
      have hp := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) b
      rw [mul_add,mul_one,mul_add (3^b),mul_one] at hb'
      omega
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show b≤k by omega)
    have hs : shortcutStep^[b] y ≤ 2^r*shortcutStep^[i] n := by
      rw [hk,hr,add_comm (a+1),iterate_add_apply,add_comm b,iterate_add_apply]
      exact (Nat.le_mul_of_pos_left _ (shortcutSlope_pos _ _)).trans
        (shortcutSlope_mul_le_shortcutIterate _ _)
    have hnpos : 0<n := by
      have := Nat.le_of_dvd (Nat.succ_pos n) (show 2^a ∣ n+1 from ⟨v,hn⟩)
      have := Nat.pow_le_pow_right (show 0<2 by decide) ha
      omega
    apply Nat.lt_of_mul_lt_mul_left (a:=2^L)
    calc
      _ < 3^(a+b)*n := Nat.mul_lt_mul_of_pos_right hg hnpos
      _ = 3^b*(3^a*n) := by rw [add_comm,pow_add,mul_assoc]
      _ ≤ 3^b*(2^(a+1)*y) := Nat.mul_le_mul_left _ hlo
      _ = 2^(a+1)*(3^b*y) := by ring
      _ ≤ 2^(a+1)*(2^b*(2^r*shortcutStep^[i] n)) :=
        Nat.mul_le_mul_left _ (hhi.trans (Nat.mul_le_mul_left _ hs))
      _ = 2^i*shortcutStep^[i] n := by rw [hk,hr]; simp only [pow_add,mul_assoc]
      _ ≤ 2^L*shortcutStep^[i] n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hil)
  · rintro ⟨d,hd⟩
    rw [pow_succ,mul_assoc,hn] at hd
    have hvd := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^a) hd
    rw [hvd,mul_left_comm] at hw
    omega

/-- Solve 3^a*v+1 = 0 mod 2^(46-a) together with the split residue for v.
    The inverse of 3 modulo 2^46 is 46912496118443. -/
def index (a q : ℕ) :=
  let R := 2^(46-a)
  let X := 46912496118443^(a+16)*(3^a*seed a q+1)
  (R-X%R)%R

def coeff (a q t : ℕ) := seed a q+3^16*(index a q+2^(46-a)*t)
def value (a q t : ℕ) := 2^a*coeff a q t-1

private theorem phase {a q t : ℕ} :
    2^(46-a) ∣ 3^a*coeff a q t+1 := by
  let R := 2^(46-a)
  let X := 46912496118443^(a+16)*(3^a*seed a q+1)
  have hr : 0<R := by unfold R; positivity
  have inv : 3*46912496118443 ≡ 1 [MOD R] :=
    Nat.ModEq.of_dvd (pow_dvd_pow 2 (Nat.sub_le 46 a)) (by decide)
  have hi : 3^(a+16)*46912496118443^(a+16) ≡ 1 [MOD R] := by
    rw [← mul_pow]
    simpa only [one_pow] using inv.pow (a+16)
  have hi' : 3^(a+16)*X ≡ 3^a*seed a q+1 [MOD R] := by
    unfold X
    rw [← mul_assoc]
    simpa only [one_mul] using hi.mul_right (3^a*seed a q+1)
  have hx : X ≡ X%R [MOD R] := (Nat.mod_mod _ _).symm
  have hj : index a q+R*t ≡ R-X%R [MOD R] := by
    apply ((Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm).trans
    exact Nat.mod_mod _ _
  have hs : X+(index a q+R*t) ≡ 0 [MOD R] := by
    apply (hx.add hj).trans
    rw [Nat.add_sub_of_le (Nat.mod_lt X hr).le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have hz := hs.mul_left (3^(a+16))
  rw [mul_add,mul_zero] at hz
  have h := (hi'.symm.add_right _).trans hz
  apply Nat.modEq_zero_iff_dvd.mp
  convert h using 1
  unfold coeff R
  rw [pow_add]
  ring

theorem properties {a q : ℕ} (ha : 4≤a) (hu : a≤34) (hq : 0<q) (hl : q<14) (t : ℕ) :
    let n := value a q t
    2^a ∣ n+1 ∧ ¬2^(a+1) ∣ n+1 ∧ ¬2^35 ∣ n+1 ∧
      (∀ i, 0 < i → i ≤ 71 → n < shortcutStep^[i] n) ∧
      Split n q ∧ Contact n 4 29 ∧ MeetsSmaller n := by
  intro n
  have hv : 0<coeff a q t := by
    have hs := (OddForkTally.seed_bounds (H:=a) hq).1
    unfold coeff
    positivity
  have hn : n+1=2^a*coeff a q t := Nat.sub_add_cancel
    (show 0<2^a*coeff a q t by positivity)
  have hphase : 2^(45-a+1) ∣ 3^a*coeff a q t+1 := by
    rw [show 45-a+1=46-a by omega]
    exact phase
  obtain ⟨hs,hx⟩ := two_runs (L:=71) (a:=a) (b:=45-a) (by omega) hn hphase
    (by rw [Nat.add_sub_of_le (by omega : a≤45)]; decide)
  have ht : Split n q := (progression hq hl ha hn).mpr
    (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm
  exact ⟨⟨_,hn⟩,hx,fun h => hx ((pow_dvd_pow 2 (by omega : a+1≤35)).trans h),
    hs,ht,(split_fourth ht).1,(split_fourth ht).2.1⟩

theorem distinct {a b q r i j : ℕ} (ha : 4≤a) (hu : a≤34) (hq : 0<q) (hl : q<14)
    (hb : 4≤b) (hv : b≤34) (hr : 0<r) (hk : r<14)
    (he : value a q i=value b r j) : a=b ∧ q=r := by
  obtain ⟨h1,h2,_,_,h3,_⟩ := properties ha hu hq hl i
  obtain ⟨h4,h5,_,_,h6,_⟩ := properties hb hv hr hk j
  rw [he] at h1 h2 h3
  refine ⟨?_,disjoint h3 h6⟩
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim (h2 ((pow_dvd_pow 2 h).trans h4))
  · exact h
  · exact False.elim (h5 ((pow_dvd_pow 2 h).trans h1))

/-- Only the sizes of explicit CRT representatives are evaluated here. -/
def pairs := (((List.range 31).map (·+4)) ×ˢ ((List.range 13).map (·+1))).filter
      (fun p => decide (value p.1 p.2 0 < 2^71))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 25000 in
theorem tally : pairs.length=312 := by decide

private theorem ranges {a q : ℕ} (h : (a,q) ∈ pairs) :
    4≤a ∧ a≤34 ∧ 0<q ∧ q<14 ∧ value a q 0<2^71 := by
  simp only [pairs,List.mem_filter,List.mem_product,List.mem_map,List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨i,hi,ha⟩,⟨j,hj,hq⟩⟩,hl⟩ := h
  exact ⟨by omega,by omega,by omega,by omega,hl⟩

/-- A list of 312 distinct starts with genuine long survival outside
    the 35-odd set. The conclusion is a smaller meeting. -/
theorem survivors : ∃ l : List ℕ, l.length=312 ∧ l.Nodup ∧
    ∀ n ∈ l, n<2^71 ∧ ¬2^35 ∣ n+1 ∧
      (∀ i, 0 < i → i ≤ 71 → n < shortcutStep^[i] n) ∧
      Contact n 4 29 ∧ MeetsSmaller n := by
  refine ⟨pairs.map (fun p => value p.1 p.2 0),by rw [List.length_map,tally],?_,?_⟩
  · have hp : pairs.Nodup := by
      unfold pairs
      apply List.Nodup.filter
      exact (List.nodup_range.map (fun _ _ h => Nat.add_right_cancel h)).product
        (List.nodup_range.map (fun _ _ h => Nat.add_right_cancel h))
    apply hp.map_on
    rintro ⟨a,q⟩ h ⟨b,r⟩ k he
    obtain ⟨ha,hu,hq,hl,_⟩ := ranges h
    obtain ⟨hb,hv,hr,hk,_⟩ := ranges k
    obtain ⟨rfl,rfl⟩ := distinct (i:=0) (j:=0) ha hu hq hl hb hv hr hk he
    rfl
  · intro n hn
    obtain ⟨⟨a,q⟩,hp,rfl⟩ := List.mem_map.mp hn
    obtain ⟨ha,hu,hq,hl,ht⟩ := ranges hp
    obtain ⟨_,_,h35,hs,_,hc,hm⟩ := properties ha hu hq hl 0
    exact ⟨ht,h35,hs,hc,hm⟩

#print axioms survivors
#print axioms properties
#print axioms distinct
#print axioms tally
end CollatzConjecture.OddForkTwoRuns

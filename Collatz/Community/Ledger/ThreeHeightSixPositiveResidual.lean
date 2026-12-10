import Collatz.Community.Ledger.ThreeShallowMergeResidual

/-! # The nonmerging height-six residual in positive coordinates

The two coordinate equations retain the original 224 parameter and fix both
odd parts. The retained height-four 303 comparison at centre 4411 bounds the
upper grade by 32 at the same cofactor. All four comparison clauses remain obligations,
including the positive defect. This follows the ordinary construction in
n-1987219bf5 and the preceding shallow-ray and merge reduction.
-/

namespace CollatzConjecture.ThreeHeightSixPositiveResidual

open ThreeShallowMergeResidual
open private run minus_run shallow_two from Collatz.Community.Ledger.ThreeShallowMergeResidual

def Coordinates (t e u h w : ℕ) : Prop :=
  0 < u ∧ u%2=1 ∧ u%3≠0 ∧ 0 < w ∧ w%2=1 ∧ w%3≠0 ∧ 3 ≤ h ∧
    2^e*u=449+729*t ∧ 1+2^(h-1)*w=3^(e+1)*u

def Shallow (k : ℕ) : Prop := k%27=25 ∨ k%81=66
abbrev Q (P : ℕ → Prop) (b : ℕ) := P b ↔ P (9*b-1)
abbrev A (P : ℕ → Prop) (h w : ℕ) := P w ↔ P (1+2^h*w)
abbrev Low303 (P : ℕ → Prop) := ∀ i, ¬ 2^27 ∣ 272+432*i → Q P (91+144*i)

def PositiveDefectResidual (P : ℕ → Prop) : Prop :=
  (∀ k, ¬ 2^28 ∣ 56+72*k → ¬ Shallow k → k%16≠9 → Q P (244+288*k)) ∧
  Low303 P ∧
  (∀ z, ¬ 2^26 ∣ 46+162*z → Q P (82+288*z)) ∧
  (∀ t e u h w, Coordinates t e u h w → ¬ Shallow (9+16*t) → A P (min h 32) w)

private theorem doubled (e x : ℕ) : 2^(e+1)*x=2*(2^e*x) := by rw [pow_succ]; ring

private theorem odd_factor (n : ℕ) (hn : 0 < n) :
    ∃ e u : ℕ, 0 < u ∧ u%2=1 ∧ 2^e*u=n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases odd : n%2=1
    · exact ⟨0,n,hn,odd,by simp⟩
    have half : 0 < n/2 := by omega
    obtain ⟨e,u,up,uo,eq⟩ := ih (n/2) (Nat.div_lt_self hn (by decide)) half
    exact ⟨e+1,u,up,uo,by rw [doubled,eq]; omega⟩

private theorem odd_unique (e f u v : ℕ) (ou : u%2=1) (ov : v%2=1)
    (same : 2^e*u=2^f*v) : e=f ∧ u=v := by
  induction e generalizing f with
  | zero =>
    cases f with
    | zero => exact ⟨rfl,by simpa only [pow_zero,Nat.one_mul] using same⟩
    | succ f => rw [pow_zero,Nat.one_mul,doubled] at same; omega
  | succ e ih =>
    cases f with
    | zero => rw [doubled,pow_zero,Nat.one_mul] at same; omega
    | succ f =>
      rw [doubled,doubled] at same
      obtain ⟨ef,uv⟩ := ih f (by omega)
      exact ⟨congrArg Nat.succ ef,uv⟩

private theorem unit_factor (a b n : ℕ) (eq : a*b=n) (unit : n%3≠0) : b%3≠0 := by
  intro bad
  have d : 3 ∣ b := by omega
  have dn := dvd_mul_of_dvd_right d a
  rw [eq] at dn
  omega

private theorem with_three (t e u : ℕ) (shape : 2^e*u=449+729*t) :
    2^e*(3*u)=1347+2187*t := by
  rw [show 2^e*(3*u)=3*(2^e*u) by ring,shape]
  ring

private theorem after_crest (e u : ℕ) : 3^e*(3*u)=3^(e+1)*u := by rw [pow_succ]; ring

private theorem two_heights (h w : ℕ) (hh : 3 ≤ h) :
    2^(h-1)*w=4*(2^(h-3)*w) ∧ 2^h*w=8*(2^(h-3)*w) := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hh
  rw [show h-1=a+2 by omega,show h-3=a by omega,show h=a+3 by omega]
  simp only [pow_add]
  constructor <;> ring

private theorem coords_from_nonmerge (t : ℕ) (notM : ¬ Merge t) :
    ∃ e u h w : ℕ, Coordinates t e u h w := by
  obtain ⟨e,u,up,uo,shape⟩ := odd_factor (449+729*t) (by omega)
  have uu := unit_factor (2^e) u _ shape (by omega)
  let y := 3^(e+1)*u
  have odd_y : y%2=1 :=
    Nat.odd_iff.mp (((by decide : Odd (3:ℕ)).pow).mul (Nat.odd_iff.mpr uo))
  have residue : y%4=1 := by
    by_contra no
    have other : y%4=3 := by omega
    apply notM
    exact ⟨e,3*u,by omega,by omega,(with_three t e u shape).symm,
      by rw [after_crest]; exact other⟩
  have triple : y=3*(3^e*u) := by dsimp only [y]; rw [pow_succ]; ring
  have pospart : 0 < 3^e*u := by positivity
  let s := (y-1)/4
  have four : 1+4*s=y := by dsimp only [s]; omega
  have sp : 0 < s := by omega
  have su : s%3≠0 := by omega
  obtain ⟨a,w,wp,wo,eq⟩ := odd_factor s sp
  have wu := unit_factor (2^a) w _ eq su
  refine ⟨e,u,a+3,w,up,uo,uu,wp,wo,wu,by omega,shape,?_⟩
  have bits : 2^(a+3-1)*w=4*s := by
    rw [show a+3-1=a+2 by omega,pow_add,← eq]
    ring
  rw [bits]
  exact four

private theorem nonmerge_from_coords (t e u h w : ℕ) (co : Coordinates t e u h w) :
    ¬ Merge t := by
  obtain ⟨_,uo,_,_,_,_,hh,shape,positive⟩ := co
  rintro ⟨f,m,_,mo,other,last⟩
  have same := (with_three t e u shape).trans other
  obtain ⟨ef,um⟩ := odd_unique e f (3*u) m (by omega) mo same
  rw [← ef,← um,after_crest,← positive,(two_heights h w hh).1] at last
  omega

/-- Every nonmerging source has coordinates, and every coordinate tuple belongs to one. -/
private theorem coordinates_iff (t : ℕ) :
    (∃ e u h w : ℕ, Coordinates t e u h w) ↔ ¬ Merge t := by
  constructor
  · rintro ⟨e,u,h,w,co⟩
    exact nonmerge_from_coords t e u h w co
  · exact coords_from_nonmerge t

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

private theorem halves (a w : ℕ) : P (2^a*w) ↔ P w := by
  induction a with
  | zero => simp
  | succ a ih =>
    have step := run hp 1 0 2 0 1 (by decide +kernel) (2^a*w)
    simp only [Nat.zero_add,Nat.one_mul] at step
    rw [doubled]
    exact step.trans ih

/-- In the positive coordinates, the donor comparison identifies the full physical defect. -/
theorem transport (t e u h w : ℕ) (co : Coordinates t e u h w) (donor : Q P (532+864*t)) :
    Q P (2836+4608*t) ↔ A P h w := by
  obtain ⟨up,_,_,_,_,_,hh,shape,positive⟩ := co
  let s := 2^(h-3)*w
  have four : 3^(e+1)*u=1+4*s := positive.symm.trans
    (congrArg (fun x : ℕ => 1+x) (two_heights h w hh).1)
  have before := with_three t e u shape
  have afterward := (after_crest e u).trans four
  have a := minus_run hp e (3*u) (by omega)
  have b := minus_run hp e (9*u) (by omega)
  rw [show 2^e*(3*u)-1=1346+2187*t by omega,
      show 3^e*(3*u)-1=4*s by omega] at a
  have before9 : 2^e*(9*u)=3*(1347+2187*t) := by
    rw [← before]
    ring
  have after9 : 3^e*(9*u)=3*(1+4*s) := by rw [← afterward]; ring
  rw [show 2^e*(9*u)-1=4040+6561*t by omega,
      show 3^e*(9*u)-1=2+12*s by omega] at b
  have lower := run hp 4 2836 4608 532 864 (by decide +kernel) t
  have upperB := run hp 9 25523 41472 1346 2187 (by decide +kernel) t
  have upperC := run hp 5 4787 7776 4040 6561 (by decide +kernel) t
  have hh4 : P (4*s) ↔ P s := halves hp 2 s
  have left := a.trans (hh4.trans (halves hp (h-3) w))
  have ho := run hp 2 2 12 2 9 (by decide +kernel) s
  have oho := run hp 3 1 8 2 9 (by decide +kernel) s
  have right := b.trans (ho.trans oho.symm)
  have hi : 2^h*w=8*s := (two_heights h w hh).2
  have low_end := lower.trans (donor.trans
    (by simpa only [show 9*(532+864*t)-1=4787+7776*t by omega] using upperC.trans right))
  have up_end := upperB.trans left
  unfold Q A
  rw [show 9*(2836+4608*t)-1=25523+41472*t by omega,hi,low_end,up_end]
  exact iff_comm

private theorem fixed32 (low : Low303 P) (z : ℕ) :
    P (1+2^32*z) ↔ P (1+2^33*z) := by
  have keep : ¬ 2^27 ∣ 272+432*(30+2^31*z) := by
    intro d
    have bad : 32 ∣ 272+432*(30+2^31*z) := dvd_trans (by decide) d
    norm_num1 at bad
    omega
  have price := low (30+2^31*z) keep
  apply (ThreeGradeLadder.ladder4411 hp 32 35 2 z (by decide) (by decide)).mp
  rw [show 4411+2^35*3^2*z=91+144*(30+2^31*z) by ring]
  exact price

/-- The retained 303 clause alone bounds the upper grade at the original cofactor. -/
theorem cap (low : Low303 P) (h w : ℕ) : A P h w ↔ A P (min h 32) w := by
  by_cases small : h ≤ 32
  · rw [Nat.min_eq_left small]
  have large : 32 ≤ h := by omega
  have walk (d : ℕ) : P (1+2^32*w) ↔ P (1+2^(32+d)*w) := by
    induction d with
    | zero => rfl
    | succ d ih =>
      have edge := fixed32 hp low (2^d*w)
      rw [show 2^32*(2^d*w)=2^(32+d)*w by rw [pow_add]; ring,
          show 2^33*(2^d*w)=2^(32+(d+1))*w by rw [show 32+(d+1)=33+d by omega,pow_add]; ring] at edge
      exact ih.trans edge
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le large
  unfold A
  rw [Nat.min_eq_right large,hd,← walk d]

omit hp in
private theorem immediate_merge (t : ℕ) (h : t%4=0) : Merge t := by
  refine ⟨0,1347+2187*t,by omega,by omega,by simp,?_⟩
  simp only [pow_zero,Nat.one_mul]
  omega

private theorem shallow_donor (low : Low303 P) (k : ℕ) (hk : k%27=25) :
    Q P (244+288*k) := by
  let z := k/27
  have form : k=25+27*z := by have hf := Nat.mod_add_div k 27; rwa [hk,eq_comm] at hf
  have keep : ¬ 2^27 ∣ 272+432*(30+32*z) := by
    intro d
    have bad : 32 ∣ 272+432*(30+32*z) := dvd_trans (by decide) d
    omega
  rw [form]
  exact (shallow_two hp z).mpr (low _ keep)

/-- A nonmerging source has a low donor outside height six. -/
private theorem donor_label (pos : PositiveDefectResidual P) (t : ℕ) (notM : ¬ Merge t) :
    Q P (532+864*t) := by
  have t4 : t%4≠0 := fun z => notM (immediate_merge t z)
  let k := 1+3*t
  have eq : 244+288*k=532+864*t := by dsimp only [k]; ring
  rw [← eq]
  by_cases shallow : k%27=25
  · exact shallow_donor hp pos.2.1 k shallow
  have keep : ¬ 2^28 ∣ 56+72*k := by
    intro d
    have bad : 32 ∣ 56+72*k := dvd_trans (by decide) d
    dsimp only [k] at bad
    omega
  have outside : ¬ Shallow k := by
    rintro (h | h)
    · exact shallow h
    · dsimp only [k] at h
      omega
  exact pos.1 k keep outside (by dsimp only [k]; omega)

private theorem to_refined (pos : PositiveDefectResidual P) : RefinedResidualQ P := by
  refine ⟨?_,pos.2.1,pos.2.2.1⟩
  intro k low keep
  have outside : ¬ Shallow k := by
    rintro (h | h)
    · exact keep (Or.inr (Or.inl h))
    · exact keep (Or.inr (Or.inr h))
  by_cases height : k%16=9
  · let t := k/16
    have form : k=9+16*t := by have hf := Nat.mod_add_div k 16; rwa [height,eq_comm] at hf
    have notM : ¬ Merge t := fun m => keep (Or.inl ⟨t,form,m⟩)
    obtain ⟨e,u,h,w,co⟩ := (coordinates_iff t).mpr notM
    have bounded := pos.2.2.2 t e u h w co (by rwa [← form])
    have uncapped := (cap hp pos.2.1 h w).mpr bounded
    have result := (transport hp t e u h w co (donor_label hp pos t notM)).mpr uncapped
    rw [form,show 244+288*(9+16*t)=2836+4608*t by ring]
    exact result
  · exact pos.1 k low outside height

private theorem of_all_rows
    (all224 : ∀ k, Q P (244+288*k)) (all303 : ∀ i, Q P (91+144*i))
    (all314 : ∀ z, Q P (82+288*z)) : PositiveDefectResidual P := by
  have low : Low303 P := fun i _ => all303 i
  refine ⟨fun k _ _ _ => all224 k,low,fun z _ => all314 z,?_⟩
  intro t e u h w co _
  have source := all224 (9+16*t)
  have donor := all224 (1+3*t)
  rw [show 244+288*(9+16*t)=2836+4608*t by ring] at source
  rw [show 244+288*(1+3*t)=532+864*t by ring] at donor
  exact (cap hp low h w).mp ((transport hp t e u h w co donor).mp source)

/- The accepted refined-residual equivalences supply the global conclusions. -/

/-- The four remaining clauses are jointly equivalent to all three bottom comparisons. -/
theorem allBottom_iff_positive : ThreeGlobalResidual.AllBottomQ P ↔ PositiveDefectResidual P := by
  constructor
  · intro all
    exact of_all_rows hp all.1 all.2.1 all.2.2
  · intro pos
    exact (ThreeShallowMergeResidual.allBottom_iff_refined hp).mpr (to_refined hp pos)

omit hp in
/-- Collatz is equivalent to the entire four-clause positive residual. -/
theorem collatz_iff_positive : (∀ n, 0 < n → ReachesOne n) ↔ PositiveDefectResidual ReachesOne := by
  have invariant (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) := by
    rw [reachesOne_iff_shortcut n,reachesOne_iff_shortcut (shortcutStep n)]
    exact (shortcutReachesOne_step_iff n).symm
  exact ThreeShallowMergeResidual.collatz_iff_refined.trans
    ((ThreeShallowMergeResidual.allBottom_iff_refined invariant).symm.trans
      (allBottom_iff_positive invariant))

#print axioms transport
#print axioms cap
#print axioms allBottom_iff_positive
#print axioms collatz_iff_positive

end CollatzConjecture.ThreeHeightSixPositiveResidual

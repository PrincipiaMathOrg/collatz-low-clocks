import Collatz.Community.Ledger.TriplingPositiveGermAlignment
import Collatz.Community.Ledger.TriplingPositiveGermRows

/-! Finite ordinary and tower-fork comparison on the positive mixed germs. The selected physical rays avoid the 36-class rank. -/

/-! The surplus clock case for a mixed contact at a charged-class rank.
At most one halving can occur on the short branch. Ternary integrality fixes
the binary center at -1 (zero halvings) or -2 (one halving). -/
namespace CollatzConjecture.MixedAlignment
open Function TriplingMixedFork

/-- After exactly one halving to a point that eventually reaches -1, the initial
binary offset is negative and has the explicit rational value -(2/3)^h. -/
theorem one_even_bin {q : ℤ} (hq : q%2=1) {p : TriplingMixedFork.State} (i : ℕ)
    (one : halves q i p=1) (hit : ((step q)^[i] p).bin=0) :
    ∃ h : ℕ, (3:ℤ)^h*p.bin = -q*(2:ℤ)^h := by
  induction i generalizing p with
  | zero => simp [halves] at one
  | succ i ih =>
    rw [iterate_succ_apply] at hit
    unfold halves at one
    by_cases par : p.bin%2=0
    · simp [par] at one
      obtain ⟨h,hh⟩ := ih one hit
      simp [step,par] at hh
      have twice : 2*(3*p.bin/2)=3*p.bin := by omega
      exact ⟨h+1,by rw [pow_succ,pow_succ]; linear_combination 2*hh - (3:ℤ)^h*twice⟩
    · simp [par] at one
      have hz := all_odd_bin i (p:=step q p) (by omega) hit
      simp [step,par] at hz
      exact ⟨0,by simp; omega⟩

private theorem small_halves {num den l r d : ℕ} (p : num<den)
    (bound : den*2^r*3^l*3^d ≤ 9*num*2^l) : d ≤ 1 := by
  by_contra! h
  obtain ⟨j,hj⟩ : ∃ j, d=2+j := ⟨d-2,by omega⟩
  have t : 9 ≤ 3^d := by rw [hj,pow_add]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have s : 2^l ≤ 3^l := Nat.pow_le_pow_left (by decide) _
  have bad : 9*num*2^l < den*2^r*3^l*3^d :=
    calc 9*num*2^l < 9*den*2^l := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
         _ = den*2^l*9 := by ring
         _ ≤ den*2^r*3^l*3^d := Nat.mul_le_mul (Nat.mul_le_mul
             (Nat.le_mul_of_pos_right _ (by positivity)) s) t
  omega

/-- Except for the charged reverse-gate candidate, the finite table already
precludes a surplus contact. At that candidate the original 128 charge
forces a strict price overrun. -/
theorem no_pay_surplus_frontier {P : MixedFreeProfiles.Profile}
    (member : P ∈ MixedFreeProfiles.Frontier.profiles)
    {q : ℤ} (hq : q%2=1) (_qp : 0<q) {s y : TriplingMixedFork.State}
    {r i l : ℕ} (hl : 0<l)
    (bin : s.bin=0) (ter : s.ter=(P.height:ℚ)) (slope : s.slope=1)
    (join : (step q)^[i+l] ((scale 2)^[r] s) = (step q)^[i] y) :
    ¬OfferedRank P y := by
  rintro ⟨⟨unit,bound,_⟩,admission⟩
  let d := halves q i y
  obtain ⟨zero,coh,sc⟩ := seed_scale q P.height r (i+l) bin ter slope hq
  rw [join] at zero coh sc
  have count := end_slope q i y
  change ((step q)^[i] y).slope*2^i*3^d=y.slope*3^i at count
  rw [pow_add,pow_add] at sc
  have eq : y.slope*2^l=(2:ℚ)^r*3^l*3^d := by
    apply mul_right_cancel₀ (by positivity : (3:ℚ)^i ≠ 0)
    linear_combination 3^d*sc-2^l*count
  have fee : P.denominator*2^r*3^l*3^d ≤ 9*P.numerator*2^l := by
    have := mul_le_mul_of_nonneg_right bound (by positivity : 0≤(2:ℚ)^l)
    rw [mul_assoc,eq] at this
    exact_mod_cast (show (P.denominator:ℚ)*2^r*3^l*3^d ≤ 9*P.numerator*2^l by linarith only [this])
  have numlt := MixedFreeProfiles.Frontier.numerator_lt_denominator member
  have dsmall := small_halves numlt fee
  have physical := (coherent_iter q _ i y hq).mp coh
  unfold coherent at physical
  have difference : (2:ℚ)^l*((q:ℚ)*y.ter-y.bin) =
      (q:ℚ)*P.height*2^r*3^l*3^d := by
    linear_combination -(2:ℚ)^l*physical + ((q:ℚ)*P.height)*eq
  have qnz : q≠0 := by omega
  have binform : y.bin= -q*(d:ℤ) := by
    rcases (show d=0 ∨ d=1 by omega) with ed|ed
    · simp [ed,all_odd_bin i ed zero]
    · obtain ⟨h,a⟩ := one_even_bin hq i ed zero
      have hz := MixedPositiveShadow.ternary_height_zero unit qnz difference a
      simpa [hz,ed] using a
  have val : (2:ℚ)^l*(y.ter+(d:ℚ)) =
      (P.height:ℚ)*2^r*3^(l+d) := by
    apply mul_left_cancel₀ (by exact_mod_cast qnz : (q:ℚ)≠0)
    rw [binform] at difference
    push_cast at difference
    rw [pow_add]
    linear_combination difference
  have exp := Nat.pow_le_pow_left (by decide : 2 ≤ 3) l
  have lower : (2:ℚ)^l ≤ 2^r*3^l*3^d := by
    exact_mod_cast exp.trans (calc 3^l ≤ 2^r*3^l := Nat.le_mul_of_pos_left _ (by positivity)
                                   _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity))
  have ge : 1 ≤ y.slope := by
    apply (le_of_mul_le_mul_right _ (by positivity : 0<(2:ℚ)^l)); simpa [eq] using lower
  rcases admission with direct | ⟨rev,price⟩
  · have cheap : (P.numerator:ℚ)<P.denominator := by exact_mod_cast numlt
    have := mul_le_mul_of_nonneg_left ge (Nat.cast_nonneg P.denominator (α:=ℚ))
    linarith only [cheap,direct,this]
  have congr : (P.height*2^r*3^(l+d))%81 = ((9+d)*2^l)%81 :=
    MixedPositiveShadow.reverse_mod_eighty_one rev (by exact_mod_cast val)
  have cand : MixedFreeProfiles.Frontier.AheadCandidate P l r d := ⟨hl,fee,Or.inr congr⟩
  apply MixedFreeProfiles.Frontier.noFundedSurplus member cand
  intro de
  have yb : y.bin=0 := by simp [binform,de]
  have paid := mul_le_mul_of_nonneg_right (price yb) (by positivity : 0≤(2:ℚ)^l)
  rw [mul_assoc,eq,de,pow_zero,mul_one] at paid
  exact_mod_cast (show 152*(P.denominator:ℚ)*2^r*3^l ≤ 9*P.numerator*2^l by linarith only [paid])
private theorem coordinates {P : MixedFreeProfiles.Profile}
    (mem : P ∈ MixedFreeProfiles.Frontier.profiles) (y k r e : ℕ)
    (negative : y*(MixedFreeProfiles.orbit k ⟨y,1,1⟩).b <
       P.height*2^r*(MixedFreeProfiles.orbit k ⟨y,1,1⟩).a*3^e) :
    ¬MixedFreeProfiles.Possible P y (MixedFreeProfiles.orbit k ⟨y,1,1⟩) (2^r) e (3^e) := by
  intro contact
  let st := MixedFreeProfiles.orbit k ⟨y,1,1⟩
  change y*st.b < P.height*2^r*st.a*3^e at negative
  have denpos : 0<P.denominator := Nat.zero_lt_of_lt (MixedFreeProfiles.Frontier.numerator_lt_denominator mem)
  have pos : 0 < MixedFreeProfiles.rate P := Nat.mul_pos (by decide) denpos
  have inequality : MixedFreeProfiles.rate P*y*st.b < P.height*P.numerator*MixedFreeProfiles.cap y*st.b := by
    calc
      MixedFreeProfiles.rate P*y*st.b = MixedFreeProfiles.rate P*(y*st.b) := by ring
      _ < MixedFreeProfiles.rate P*(P.height*2^r*st.a*3^e) := Nat.mul_lt_mul_of_pos_left negative pos
      _ = P.height*(MixedFreeProfiles.rate P*2^r*st.a*3^e) := by ring
      _ ≤ P.height*(P.numerator*MixedFreeProfiles.cap y*st.b) :=
        Nat.mul_le_mul_left _ contact.price
      _ = _ := by ring
  exact MixedFreeProfiles.Frontier.noAligned mem y k r e (Nat.lt_of_mul_lt_mul_right inequality) contact

theorem no_pay_meet_frontier {P : MixedFreeProfiles.Profile}
    (hp : P ∈ MixedFreeProfiles.Frontier.profiles)
    {q : ℤ} (hq : q%2=1) (qp : 0<q) {s y : TriplingMixedFork.State}
    {N r : ℕ} (hN : 0<N) (height : P.height=N+1)
    (bin : s.bin=0) (ter : s.ter=(N:ℚ)+1) (slope : s.slope=1)
    (meet : Meet q ((scale 2)^[r] s) y) : ¬ OfferedRank P y := by
  obtain ⟨j,i,join⟩ := meet
  by_cases le : j≤i
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    intro offer
    obtain ⟨m,hm,_,_⟩ := fork_shadow bin ter hN offer.1.1 join
    have ti : y.ter=(m:ℚ)+1 := by linarith only [hm]
    exact no_pay_aligned_of (coordinates hp) hq qp hN height bin ter slope ti join (offer.1.2.2 m ti)
  · obtain ⟨l,hl⟩ : ∃ l, j=i+(l+1) := ⟨j-i-1,by omega⟩
    rw [hl] at join
    exact no_pay_surplus_frontier hp hq qp (by omega) bin (by simpa [height] using ter) slope join

/-- At each of the 23 open physical profiles recorded by Frontier.profiles,
the specified mixed seed has no finite gate-free forest ending in an affordable
purchase or the interval. The only required actual charge is the dyadic-zero
reverse-gate test built into OfferedRank. -/
theorem no_pay_forest_frontier {P : MixedFreeProfiles.Profile}
    (hp : P ∈ MixedFreeProfiles.Frontier.profiles)
    {q : ℤ} (hq : q%2=1) (qp : 0<q) {s : TriplingMixedFork.State}
    {N : ℕ} (hN : 0<N) (height : P.height=N+1)
    (bin : s.bin=0) (ter : s.ter=(N:ℚ)+1) (slope : s.slope=1) :
    ¬ Finishes q (OfferedRank P) s := by
  intro tree
  obtain ⟨y,r,hy,meet⟩ := first_contact_necessity hq bin tree
  exact no_pay_meet_frontier hp hq qp hN height bin ter slope meet hy

end CollatzConjecture.MixedAlignment

namespace CollatzConjecture.MixedAlignment
open Function TriplingMixedFork

/-- The union of the native components obtained by following the upper branch
at the singular mixed point. -/
def Trapped (q : ℤ) (s y : State) : Prop :=
  ∃ r : ℕ, Meet q ((scale 2)^[r] s) y

private theorem native_color {q : ℤ} {s x y : State} (h : Meet q x y) :
    Trapped q s x ↔ Trapped q s y := by
  constructor
  · rintro ⟨r,a⟩; exact ⟨r,a.trans h⟩
  · rintro ⟨r,a⟩; exact ⟨r,a.trans h.symm⟩

private theorem upper_color {q : ℤ} {s x : State} (base : s.bin=0) (sing : x.bin=0)
    (hx : Trapped q s x) : Trapped q s (scale 2 x) := by
  obtain ⟨r,a⟩ := hx
  have p : UpperPath q s r ((scale 2)^[r] s) := by
    clear a
    induction r with
    | zero => exact UpperPath.refl
    | succ r ih =>
      have nz : ((scale 2)^[r] s).bin=0 := by
        clear ih; induction r with
        | zero => exact base
        | succ r ih => rw [iterate_succ_apply']; simp [scale,ih]
      simpa only [iterate_succ_apply'] using ih.upper nz
  exact ⟨r+1,upper_path_meet base ((p.ordinary a).upper sing)⟩

/-- On either side of the partition, at least one of the arithmetic fork's
two possible continuations preserves that side. This applies when the tree
branches on the prospective donor as well as on the target. -/
theorem fork_color {q : ℤ} (hq : q%2=1) {s x : State} (base : s.bin=0)
    (even : x.bin%2=0) :
    (Trapped q s x ↔ Trapped q s (lower x)) ∨
    (Trapped q s x ↔ Trapped q s (scale 2 x)) := by
  by_cases sing : x.bin=0
  · by_cases hx : Trapped q s x
    · exact Or.inr ⟨fun _ => upper_color base sing hx, fun _ => hx⟩
    · left
      apply iff_of_false hx
      intro hl
      apply hx
      have lo : (lower x).bin=0 := by simp [lower,sing]
      have h := upper_color base lo hl
      have eq : scale 2 (lower x)=x := by
        ext <;> simp [scale,lower,sing] <;> ring
      exact eq ▸ h
  · exact (nonsingular_fork hq x even sing).imp native_color native_color

/-- Finite comparisons over the specialized germs. Any two offered
endpoints are identified, which includes every lawful purchased gate,
and two endpoints reaching the initial interval. -/
inductive FiniteComparison (q : ℤ) (P : MixedFreeProfiles.Profile) : State → State → Prop
  | native {x y} : Meet q x y → FiniteComparison q P x y
  | offered {x y} : OfferedRank P x → OfferedRank P y → FiniteComparison q P x y
  | symm {x y} : FiniteComparison q P x y → FiniteComparison q P y x
  | trans {x y z} : FiniteComparison q P x y → FiniteComparison q P y z → FiniteComparison q P x z
  | fork {x y} : x.bin%2=0 → FiniteComparison q P (lower x) y →
      FiniteComparison q P (scale 2 x) y → FiniteComparison q P x y

theorem comparison_color {P : MixedFreeProfiles.Profile}
    (member : P ∈ MixedFreeProfiles.Frontier.profiles)
    {q : ℤ} (hq : q%2=1) (qp : 0<q) {s x y : State}
    {N : ℕ} (hN : 0<N) (height : P.height=N+1)
    (bin : s.bin=0) (ter : s.ter=(N:ℚ)+1) (slope : s.slope=1)
    (cert : FiniteComparison q P x y) : Trapped q s x ↔ Trapped q s y := by
  have outside {z} (h : OfferedRank P z) : ¬Trapped q s z := by
    rintro ⟨r,m⟩
    exact no_pay_meet_frontier member hq qp hN height bin ter slope m h
  induction cert with
  | native h => exact native_color h
  | offered a b => exact iff_of_false (outside a) (outside b)
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | fork even _ _ lo hi =>
    exact (fork_color hq bin even).elim (fun h => h.trans lo) (fun h => h.trans hi)

private theorem negative_trapped {q : ℤ} (qp : 0<q) {s y : State} (src : s.bin=0)
    (h : Trapped q s y) : y.bin<q := by
  obtain ⟨r,j,i,join⟩ := h
  have zero0 : ((scale 2)^[r] s).bin=0 := by
    clear join; induction r with
    | zero => exact src
    | succ r ih => rw [iterate_succ_apply']; simp [scale,ih]
  have zero : ((step q)^[j] ((scale 2)^[r] s)).bin=0 := by
    clear join; induction j with
    | zero => exact zero0
    | succ j ih => rw [iterate_succ_apply']; simp [step,ih]
  rw [join] at zero
  clear join zero0
  induction i generalizing y with
  | zero => change y.bin=0 at zero; omega
  | succ i ih =>
    rw [iterate_succ_apply] at zero
    have low := ih zero
    unfold step at low; split at low <;> simp only at low <;> omega

/-- No mixed-point finite comparison joins the singular upper seed to a
donor whose dyadic value is nonnegative after an ordinary prefix.
The conclusion allows arbitrary branching, reversal and composition. -/
theorem no_comparison_frontier {P : MixedFreeProfiles.Profile}
    (member : P ∈ MixedFreeProfiles.Frontier.profiles)
    {q : ℤ} (hq : q%2=1) (qp : 0<q) {s x : State}
    {N : ℕ} (hN : 0<N) (height : P.height=N+1)
    (bin : s.bin=0) (ter : s.ter=(N:ℚ)+1) (slope : s.slope=1)
    (j : ℕ) (positiveSide : q ≤ ((step q)^[j] x).bin) :
    ¬ FiniteComparison q P s x := by
  intro cert
  have source : Trapped q s s := ⟨0,Meet.refl _ _⟩
  have target := (comparison_color member hq qp hN height bin ter slope cert).mp source
  have next := (native_color (meet_iter q j x)).mp target
  exact (not_lt_of_ge positiveSide) (negative_trapped qp bin next)

end CollatzConjecture.MixedAlignment

namespace CollatzConjecture.MixedProfileRealization

/-- On each arithmetic ray a+3^m·t one can reach any prescribed depth at
zero dyadically, while taking t arbitrarily large. -/
theorem ray {a : ℕ} (h m lo : ℕ) :
    ∃ t, lo ≤ t ∧ 2^h ∣ a+3^m*t := by
  have cop : Nat.Coprime (2^h) (3^m) :=
    ((by decide : Nat.Coprime 2 3).pow_left h).pow_right m
  obtain ⟨z,hbin,hter⟩ := Nat.chineseRemainder cop 0 a
  let w := z + (a+lo+1)*2^h*3^m
  have pos2 : 0 < 2^h := by positivity
  have pos3 : 0 < 3^m := by positivity
  have hbig : a + 3^m*lo ≤ w := by
    have u : a+lo+1 ≤ (a+lo+1)*2^h := Nat.le_mul_of_pos_right _ pos2
    have v := Nat.mul_le_mul_right (3^m) u
    have w' : a ≤ a*3^m := Nat.le_mul_of_pos_right _ pos3
    dsimp [w]
    nlinarith
  have hza : Nat.ModEq (3^m) z w := by
    apply Nat.left_modEq_add_iff.mpr
    exact dvd_mul_left _ _
  have hz0 : Nat.ModEq (2^h) z w := by
    apply Nat.left_modEq_add_iff.mpr
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have ad : a ≤ w := by omega
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' ad).mp (hter.symm.trans hza)
  have heq : w=a+3^m*t := by omega
  refine ⟨t,?_,?_⟩
  · rw [heq,Nat.add_le_add_iff_left] at hbig
    exact Nat.le_of_mul_le_mul_left hbig pos3
  · rw [←heq]
    exact Nat.modEq_zero_iff_dvd.mp (hz0.symm.trans hbin)

/-- Vary the physical cofactor by a multiple of 3^m while approaching
the binary center v=-1, at an arbitrary lower bound on the new cofactor. -/
theorem physical {N : ℕ} (odd : N%2=1) (D h m lo : ℕ) :
    ∃ t, lo ≤ t ∧ 3^m ∣ t ∧ 2^h ∣ (N + 2*3^(D+2)*t)+1 := by
  obtain ⟨s,hs,hh⟩ := ray (a := (N+1)/2) h (D+2+m) lo
  refine ⟨3^m*s,?_,dvd_mul_right _ _,?_⟩
  · have := Nat.le_mul_of_pos_left s (by positivity : 0<3^m)
    omega
  · have hn : N+1=2*((N+1)/2) := by omega
    convert dvd_mul_of_dvd_right hh 2 using 1
    rw [pow_add (3 : ℕ) (D+2) m]
    nlinarith only [hn]

end CollatzConjecture.MixedProfileRealization

/-! Physical mixed witnesses for the 14 common-rank residues in n-4d05a31295. -/
namespace CollatzConjecture.MixedFreeProfiles.Frontier.Joint
open Function TriplingMixedFork MixedAlignment

/-- The mask factors in the same order as in TriplingClockThreeJointFourthTreeA. -/
def marks : List Mark := marks27.tail ++
  [(1024,1,576),(512,1,352),(512,1,288),(256,1,16),(256,1,176),(128,1,8)] ++
  [(512,9,3520),(512,9,2368),(256,9,1504),(256,9,928)]

/-- Project moduli and residues, in the order of the published 36-class rank. -/
theorem exact_mask : marks.map (fun c => (c.1*c.2.1,c.2.2)) = [(4,1),(8192,2031),(262144,194543),(4782969,1),(4782969,4782952),(1099511627776,1099511627759),(1099511627776,1099511627768),(1099511627776,1099511627775),(1099511627776,0),(72,55),(128,0),(16,9),(16,3),(32,6),(32,2),(64,4),(64,44),(128,88),(128,72),(256,144),(256,48),(512,96),(512,32),(1024,64),(1024,704),(1024,192),(1024,576),(512,352),(512,288),(256,16),(256,176),(128,8),(4608,3520),(4608,2368),(2304,1504),(2304,928)] := by decide +kernel

def retained (g d D : ℕ) : Bool :=
  (g==2 && d≤4) || (g==3 && (d≤2 || (d==3 && D==5)))

private theorem audit : rows.all (fun ⟨⟨g,d,D⟩,p⟩ => free marks g d D p == retained g d D)=true := by
  decide +kernel

private theorem factors : marks.all (fun c => decide (c.1∣2^40 ∧ c.2.1∣3^14))=true := by
  decide +kernel

theorem free_iff {g d D : ℕ} {p : Profile} (mem : ((g,d,D),p) ∈ rows) :
    free marks g d D p = true ↔ retained g d D = true := by
  have h := List.all_eq_true.mp audit _ mem
  change (free marks g d D p == retained g d D) = true at h
  rw [beq_iff_eq.mp h]

private theorem free_parent {g d D U B : ℕ} {p : Profile} (start : p.parent=2^d*U)
    (off : free marks g d D p = true) {t v : ℕ} (ht : 3^14∣t)
    (hb : B=p.parent+2^d*(2^(g+1)*9*t))
    (bin : 2^40∣v+1) (shape : 3^D*(U+2^(g+1)*9*t)=1+2^g*v) :
    ∀ c ∈ marks, B%(c.1*c.2.1)≠c.2.2 := by
  intro c hc same
  obtain ⟨a,b,r⟩ := c
  obtain ⟨ha,hb3⟩ := of_decide_eq_true (List.all_eq_true.mp factors _ hc)
  change a∣2^40 at ha
  change b∣3^14 at hb3
  change B%(a*b)=r at same
  have da : Nat.ModEq a B r := by
    change B%a=r%a
    rw [←same,Nat.mod_mod_of_dvd _ (dvd_mul_right a b)]
  have db : Nat.ModEq b B r := by
    change B%b=r%b
    rw [←same,Nat.mod_mod_of_dvd _ (dvd_mul_left b a)]
  have root : Nat.ModEq b p.parent B := by
    rw [hb]; apply Nat.left_modEq_add_iff.mpr
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hb3.trans ht) _) _
  have za : a ∣ 2^(d+g)*(v+1) := dvd_mul_of_dvd_right (ha.trans bin) _
  have gpos : 0<2^g := by positivity
  have base : (2^g-1)*2^d+B*3^D=2^(d+g)*(v+1) := by
    rw [hb,start,←Nat.mul_add,pow_add (2:ℕ) d g]
    have tg : 2^g-1+1=2^g := by omega
    calc
      _ = (2^g-1)*2^d+2^d*(3^D*(U+2^(g+1)*9*t)) := by ring
      _ = (2^g-1+1)*2^d+2^d*2^g*v := by rw [shape]; ring
      _ = _ := by rw [tg]; ring
  have rz : Nat.ModEq a ((2^g-1)*2^d + r*3^D) 0 :=
    ((da.symm.mul_right (3^D)).add_left _).trans (base ▸ Nat.modEq_zero_iff_dvd.mpr za)
  have ter := root.trans db
  have not_hit := List.all_eq_true.mp off _ hc
  change (!belongs g d D p (a,b,r))=true at not_hit
  have yes : belongs g d D p (a,b,r)=true := by
    simp only [belongs,Bool.and_eq_true,beq_iff_eq]
    exact ⟨rz,ter⟩
  simp [yes] at not_hit

/-- The selected mixed point is a cofinal limit of actual free parents at
arbitrary simultaneous dyadic and ternary precision, with the original profile. -/
theorem representatives {g d D : ℕ} {p : Profile} (mem : ((g,d,D),p) ∈ rows)
    (keep : retained g d D=true) (h m lo : ℕ) :
    ∃ t u v : ℕ, lo ≤ t ∧ 3^m ∣ t ∧ 2^h ∣ v+1 ∧
      v=p.height-1+2*3^(D+2)*t ∧ u=p.parent/2^d+2^(g+1)*9*t ∧
      0<u ∧ u%2=1 ∧ v%2=1 ∧ (2^d*u)%9=1 ∧ 3^D*u=1+2^g*v ∧
      ∀ c ∈ marks, (2^d*u)%(c.1*c.2.1)≠c.2.2 := by
  have audit := (physicalShadow mem).1
  simp only [physical,decide_eq_true_eq] at audit
  obtain ⟨up,uo,vp,vo,base,adm,shape,phase,num,den⟩ := audit
  obtain ⟨t,tlo,te,bi⟩ := MixedProfileRealization.physical vo D (max h 40) (max m 14) lo
  let u := p.parent/2^d + 2^(g+1)*9*t
  let v := p.height-1+2*3^(D+2)*t
  have hv : 3^D*u=1+2^g*v := by dsimp [u,v]; rw [Nat.mul_add,shape,pow_succ,pow_add (3:ℕ) D 2]; ring
  have parent : 2^d*u = p.parent+2^d*(2^(g+1)*9*t) := by dsimp [u]; rw [Nat.mul_add,←base]
  have t14 := (pow_dvd_pow 3 (le_max_right m 14)).trans te
  have z40 := (pow_dvd_pow 2 (le_max_right h 40)).trans bi
  have units := free_parent base ((free_iff mem).mpr keep) t14 parent z40 hv
  refine ⟨t,u,v,tlo,(pow_dvd_pow 3 (le_max_left m 14)).trans te,
    (pow_dvd_pow 2 (le_max_left h 40)).trans bi,rfl,rfl,?_,?_,?_,?_,hv,units⟩
  · dsimp [u]; omega
  · dsimp [u]; rw [show 2^(g+1)*9*t=2*(2^g*9*t) by rw [pow_succ]; ring]; omega
  · dsimp [v]; omega
  · rw [parent, Nat.add_mod, adm]
    have d9 : 9 ∣ 2^d*(2^(g+1)*9*t) := ⟨2^d*2^(g+1)*t,by ring⟩
    rw [Nat.mod_eq_zero_of_dvd d9]

/-- The arithmetic obstruction at these physical mixed points covers arbitrary
finite compositions and arbitrary finite tower-fork depth in FiniteComparison. -/
theorem no_comparison {g d D : ℕ} {p : Profile} (mem : ((g,d,D),p) ∈ rows)
    {q : ℤ} (hq : q%2=1) (qp : 0<q) {s x : TriplingMixedFork.State}
    (bin : s.bin=0) (ter : s.ter=(p.height:ℚ)) (slope : s.slope=1)
    (k : ℕ) (lower : q ≤ ((step q)^[k] x).bin) : ¬ FiniteComparison q p s x := by
  have audit := (physicalShadow mem).1
  simp only [physical,decide_eq_true_eq] at audit
  have vp := audit.2.2.1
  have height : p.height=p.height-1+1 := by omega
  have alt : s.ter=((p.height-1:ℕ):ℚ)+1 := by
    rw [ter]; exact_mod_cast height
  exact no_comparison_frontier (List.mem_map.mpr ⟨_,mem,rfl⟩) hq qp vp height bin alt slope k lower

end CollatzConjecture.MixedFreeProfiles.Frontier.Joint

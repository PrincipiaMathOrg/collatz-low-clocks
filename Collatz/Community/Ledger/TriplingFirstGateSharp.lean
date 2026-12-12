import Collatz.Community.Ledger.TriplingFirstGateLogBound
import Collatz.Community.Ledger.AdjacentMergeRow18717
import Collatz.Community.Ledger.OriginalSparseSourceWallet
import Collatz.Community.Ledger.TowerJumpIsCollatz
import Collatz.Ledger.ShortcutBlockTransport
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The CRT family realizing the original-rank logarithmic first-gate delay. -/
namespace CollatzConjecture.TriplingFirstGateSharp

open Function

set_option maxRecDepth 30000
set_option maxHeartbeats 650000
open TowerJumpIsCollatz (ss_even ss_odd)
open AdjacentMergeRow18717 (odd_run)
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd TriplingMersenneSupport

abbrev height (r : ℕ) : ℕ := 8*r
abbrev parentAt (k : ℕ) : ℕ := 10+144*k

structure Profile (r w k : ℕ) : Prop where
  depth : 40 ≤ r
  positive : 0 < w
  range : w < 2^(height r)*3^r
  form : 2^(height r)*w = 17+243*k
  ternary : 3^r ∣ 243*k
  upper : 2^(height r) ∣ (3^(height r+2)*w-1)

private theorem can_multiply {a m : ℕ} [NeZero m] (co : a.Coprime m) (b : ℕ) :
    ∃ x : ℕ, a*x ≡ b [MOD m] := by
  let z : ZMod m := (a:ZMod m)⁻¹ * b
  refine ⟨z.val,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  change (a:ZMod m)*((a:ZMod m)⁻¹*b)=b
  rw [←mul_assoc,ZMod.coe_mul_inv_eq_one a co,one_mul]

/-- Use the least CRT representative. Its nonzero ternary residue supplies
positivity, so no further shift and no loss in the bit-length bound is needed. -/
theorem choose_profile {r : ℕ} (hr : 40 ≤ r) : ∃ w k, Profile r w k := by
  let p := height r
  have near : 5 ≤ r := by omega
  have big : 5 ≤ p := by dsimp [p,height]; omega
  have hp : 0 < (2:ℕ)^p := by positivity
  have hq : 0 < (3:ℕ)^r := by positivity
  letI : NeZero ((2:ℕ)^p) := ⟨hp.ne'⟩
  letI : NeZero ((3:ℕ)^r) := ⟨hq.ne'⟩
  have cp : Nat.Coprime (2^p) (3^r) := ((by decide : Nat.Coprime 2 3).pow_left p).pow_right r
  have cp' : Nat.Coprime (3^(p+2)) (2^p) := ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  obtain ⟨a,ha⟩ := can_multiply cp' 1
  obtain ⟨b,hb⟩ := can_multiply cp 17
  let x := Nat.chineseRemainder cp a b
  let w := x.val
  have two : 3^(p+2)*w ≡ 1 [MOD 2^p] := (x.prop.1.mul_left _).trans ha
  have three : 2^p*w ≡ 17 [MOD 3^r] := (x.prop.2.mul_left _).trans hb
  have small : w < 2^p*3^r := Nat.chineseRemainder_lt_mul cp a b hp.ne' hq.ne'
  have threeLarge : 17 < 3^r := by
    exact (by decide : 17 < 3^5).trans_le (Nat.pow_le_pow_right (by decide) near)
  have wp : 0 < w := by
    by_contra! hn
    have zero : w=0 := by omega
    rw [zero,mul_zero] at three
    have e := three.symm
    rw [Nat.ModEq,Nat.mod_eq_of_lt threeLarge,Nat.zero_mod] at e
    contradiction
  have seventeen : 17 ≤ 2^p*w :=
    (by decide : 17 ≤ 2^5).trans ((Nat.pow_le_pow_right (by decide) big).trans (Nat.le_mul_of_pos_right _ wp))
  have div : 3^r ∣ (2^p*w-17) := three.symm.dvd'
  have d243 : 243 ∣ (2^p*w-17) := (Nat.pow_dvd_pow 3 near).trans div
  obtain ⟨k,hk⟩ := d243
  have form : 2^p*w=17+243*k := by omega
  have reserve : 3^r ∣ 243*k := hk ▸ div
  exact ⟨w,k,hr,wp,small,form,reserve,two.symm.dvd'⟩

private theorem extend {a b x y z : ℕ} (h : shortcutStep^[a] x=y)
    (g : shortcutStep^[b] y=z) : shortcutStep^[a+b] x=z := by
  rw [Nat.add_comm a b,iterate_add_apply,h,g]

private theorem half_run (p w : ℕ) : shortcutStep^[p] (2^p*w)=w := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [iterate_succ_apply]
    have form : (2:ℕ)^(p+1)*w=2*(2^p*w) := by rw [pow_succ]; ring
    simpa only [form,AdjacentMergeRow18717.step_even] using ih

private theorem half_bound (j x : ℕ) : x ≤ 2^j*shortcutStep^[j] x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have first : x ≤ 2*shortcutStep x := by
      by_cases e : x%2=0
      · rw [ss_even _ e]
        omega
      · rw [ss_odd _ (by omega)]
        omega
    rw [iterate_succ_apply,pow_succ]
    calc
      _ ≤ 2*shortcutStep x := first
      _ ≤ 2*(2^j*shortcutStep^[j] (shortcutStep x)) := Nat.mul_le_mul_left _ (ih _)
      _ = _ := by ring

private theorem pairs (m w : ℕ) : shortcutStep^[2*m] (1+4^m*w)=1+3^m*w := by
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
    have s : shortcutStep^[2] (1+4^(m+1)*w)=1+4^m*(3*w) := by
      have f : (4:ℕ)^(m+1)*w=4*(4^m*w) := by rw [pow_succ]; ring
      have one : shortcutStep (1+4^(m+1)*w)=2*(1+3*(4^m*w)) := by
        rw [f,ss_odd _ (by omega)]
        omega
      change shortcutStep (shortcutStep (1+4^(m+1)*w))=_
      rw [one,AdjacentMergeRow18717.step_even]
      ring
    have result := extend s (ih (3*w))
    rwa [show 2+2*m=2*(m+1) by omega,
      show (3:ℕ)^m*(3*w)=3^(m+1)*w by rw [pow_succ]; ring] at result


private theorem initial_scale {r : ℕ} (hr : 40 ≤ r) :
    (2:ℕ)^(height r-2+2*r+12) ≤ 3^(height r-2) := by
  have p : 2 ≤ height r := by dsimp [height]; omega
  have big : (2:ℕ)^(12*r) ≤ 3^(height r) := by
    dsimp [height]
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide : (2:ℕ)^12 ≤ 3^8) _
  apply Nat.le_of_mul_le_mul_left (c:=9) _ (by decide)
  calc
    _ ≤ 2^4*2^(height r-2+2*r+12) := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(4+(height r-2+2*r+12)) := (pow_add (2:ℕ) 4 _).symm
    _ ≤ 2^(12*r) := Nat.pow_le_pow_right (by decide) (by dsimp [height]; omega)
    _ ≤ 3^(height r) := big
    _ = _ := by
      conv_lhs => rw [show height r=2+(height r-2) by omega,pow_add]
      rfl

private theorem suffix_scale {r : ℕ} (hr : 40 ≤ r) :
    (2:ℕ)^(18*r) ≤ 3^(12*r-5) := by
  have big : (2:ℕ)^(19*r) ≤ 3^(12*r) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide : (2:ℕ)^19 ≤ 3^12) _
  apply Nat.le_of_mul_le_mul_left (c:=3^5) _ (by decide)
  calc
    _ ≤ 2^8*2^(18*r) := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(8+18*r) := (pow_add (2:ℕ) 8 _).symm
    _ ≤ 2^(19*r) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 3^(12*r) := big
    _ = _ := by
      conv_lhs => rw [show 12*r=5+(12*r-5) by omega,pow_add]

private theorem odd_prefix_ge {H w j : ℕ} (wp : 0<w) (clock : j ≤ H) :
    2^H*w-1 ≤ shortcutStep^[j] (2^H*w-1) := by
  have wp' : 0<2^(H-j)*w := by positivity
  have f : (2:ℕ)^H*w=2^j*(2^(H-j)*w) := by
    conv_lhs => rw [show H=j+(H-j) by omega,pow_add]
    ring
  rw [f,odd_run _ _ wp']
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)) _

/-- Eleven steps from the source's shifted upper residue land in the positive
one-two cycle with an exact dyadic increment. -/
private theorem seed_eleven {p y c : ℕ} (hp : 11 ≤ p)
    (mass : 81*y+80=2^p*c) : shortcutStep^[11] y=1+2^(p-11)*c := by
  have power : (2:ℕ)^p*c=2048*(2^(p-11)*c) := by
    conv_lhs => rw [show p=11+(p-11) by omega,pow_add]
    norm_num
    ring
  rw [power] at mass
  have mod : 80+81*y ≡ 80+81*176 [MOD 2048] := by
    change (80+81*y)%2048=(80+81*176)%2048
    omega
  have ymod := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2048 81=1)
    (Nat.ModEq.add_left_cancel' 80 mod)
  change y%2048=176 at ymod
  obtain ⟨u,hy⟩ : ∃ u, y=176+2048*u := ⟨y/2048,by have := Nat.mod_add_div y 2048; omega⟩
  have run : shortcutStep^[11] (176+2048*u)=8+81*u := by
    have ground : shortcutStep^[11] 176=8 := by decide +kernel
    have count : shortcutSlope 11 176=81 := by decide +kernel
    simpa only [show (2:ℕ)^11=2048 by decide, ground, count] using
      (shortcutIterate_add_pow 11 176 u)
  rw [hy] at mass ⊢
  rw [run]
  omega

private theorem suffix_floor {m c j : ℕ} (cap : j ≤ 2*m+1) :
    2*3^m*c ≤ shortcutStep^[j] (1+2*4^m*c) := by
  let a := j/2
  let e := j%2
  have clock : 2*a+e=j := by dsimp [a,e]; omega
  have aCap : a ≤ m := by dsimp [a]; omega
  have f : 1+2*4^m*c=1+4^a*(2*4^(m-a)*c) := by
    conv_lhs => rw [show m=a+(m-a) by omega,pow_add]
    ring
  have exit : shortcutStep^[2*a] (1+2*4^m*c)=1+3^a*(2*4^(m-a)*c) := by
    rw [f,pairs]
  have comparison : 2*3^m*c ≤ 3^a*(2*4^(m-a)*c) := calc
    _ = (2*3^a*c)*3^(m-a) := by
      conv_lhs => rw [show m=a+(m-a) by omega,pow_add]
      ring
    _ ≤ (2*3^a*c)*4^(m-a) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by ring
  have oddcase : e=0 ∨ e=1 := by dsimp [e]; omega
  rcases oddcase with eq|eq
  · have exactClock : j=2*a := by omega
    rw [exactClock,exit]
    omega
  · have exactClock : j=2*a+1 := by omega
    rw [exactClock,iterate_succ_apply',exit]
    rw [ss_odd _ (by
      have even : 3^a*(2*4^(m-a)*c)=2*(3^a*4^(m-a)*c) := by ring
      rw [even]
      omega)]
    omega

/-- The designated paper source survives every iterate through its actual
binary size. The first odd run and the finite bridge lead into a long
positive one-two shadow and leave enough reserve for every remaining halving. -/
theorem source_survives {r w k : ℕ} (a : Profile r w k) :
    let n := 2^(height r-2)*w-1
    ∀ j ≤ Nat.size n, n ≤ shortcutStep^[j] n := by
  let p := height r
  let H := p-2
  let n := 2^H*w-1
  let y := 3^H*w-1
  let m := 4*r-6
  have hr := a.depth
  have wp := a.positive
  have large : 93 ≤ p := by dsimp [p,height]; omega
  have pow2p : H+2=p := by dsimp [H]; omega
  have pform : p=2*m+12 := by dsimp [p,m,height]; omega
  have nPos : 0<n := by
    have room : 1 ≤ H := by dsimp [H]; omega
    have low : 2 ≤ 2^H := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) room
    have mul := low.trans (Nat.le_mul_of_pos_right _ a.positive)
    dsimp [n]
    omega
  have initial : shortcutStep^[H] n=y := odd_run _ _ a.positive
  obtain ⟨c,cEq⟩ := a.upper
  change 3^(p+2)*w-1=2^p*c at cEq
  have hMul : 3^(p+2)*w=81*(3^H*w) := by
    rw [show p+2=H+4 by omega,pow_add]
    norm_num
    ring
  have mEq : 81*y+80=2^p*c := by
    have hp : 0<3^H*w := by positivity
    rw [hMul] at cEq
    dsimp [y]
    omega
  have rootEleven := seed_eleven (by omega : 11 ≤ p) mEq
  have hrw : (2:ℕ)^(p-11)*c=2*4^m*c := by
    rw [show p-11=2*m+1 by omega,pow_succ,pow_mul,show (2:ℕ)^2=4 by decide]
    ring
  rw [hrw] at rootEleven
  have credit : 2^(2*r)*n ≤ 2*3^m*c := by
    apply Nat.le_of_mul_le_mul_left (c:=2^p) _ (by positivity)
    have cBound : 3^(p+1)*w ≤ 2^p*c := by
      rw [←cEq,show (3:ℕ)^(p+2)*w=3*(3^(p+1)*w) by rw [pow_succ]; ring]
      have v : 0<3^(p+1)*w := by positivity
      omega
    calc
      _ ≤ 2^(18*r)*w := by
        have e : 2^p*(2^(2*r)*(2^H*w))=2^(p+2*r+H)*w := by simp only [pow_add]; ring
        have lt : p+2*r+H ≤ 18*r := by dsimp [H,p,height]; omega
        calc
          _ ≤ 2^p*(2^(2*r)*(2^H*w)) := by
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = _ := e
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) lt)
      _ ≤ 3^(12*r-5)*w := Nat.mul_le_mul_right _ (suffix_scale hr)
      _ = 3^m*(3^(p+1)*w) := by
        rw [show 12*r-5=m+(p+1) by dsimp [m,p,height]; omega,pow_add]
        ring
      _ ≤ 3^m*(2^p*c) := Nat.mul_le_mul_left _ cBound
      _ ≤ 2^p*(2*3^m*c) := by
        rw [show 2^p*(2*3^m*c)=3^m*(2^p*c)*2 by ring]
        exact Nat.le_mul_of_pos_right _ (by decide)
  have early : 2^11*(2^(2*r)*n) ≤ y := by
    have pow : (2:ℕ)^(H+2*r+12)*w=2*(2^(H+2*r+11)*w) := by
      rw [show H+2*r+12=(H+2*r+11)+1 by omega,pow_succ]
      ring
    have bound := Nat.mul_le_mul_right w (initial_scale hr)
    change 2^(H+2*r+12)*w ≤ 3^H*w at bound
    rw [pow] at bound
    have pos : 0<2^(H+2*r+11)*w := by positivity
    have step : 2^11*(2^(2*r)*n) ≤ 2^(H+2*r+11)*w := calc
      _ ≤ 2^11*(2^(2*r)*(2^H*w)) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ = _ := by simp only [pow_add]; ring
    dsimp [y]
    omega
  have window (j : ℕ) (cap : j ≤ p) : 2^(2*r)*n ≤ shortcutStep^[j] y := by
    by_cases first : j ≤ 11
    · apply Nat.le_of_mul_le_mul_left (c:=2^11) _ (by decide)
      exact early.trans ((half_bound j y).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) first)))
    · let b := j-11
      have sc : b ≤ 2*m+1 := by dsimp [b]; omega
      rw [show j=b+11 by dsimp [b]; omega,iterate_add_apply,rootEleven]
      exact credit.trans (suffix_floor sc)
  have wSize : w<2^(p+2*r) := by
    have wBound := a.range
    change w<2^p*3^r at wBound
    rw [pow_add]
    exact wBound.trans_le (Nat.mul_le_mul_left _ (by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _))
  have full : Nat.size n ≤ H+p+2*r := by
    apply Nat.size_le.mpr
    rw [show H+p+2*r=H+(p+2*r) by omega,pow_add]
    exact (Nat.sub_le _ _).trans_lt (Nat.mul_lt_mul_of_pos_left wSize (by positivity))
  change ∀ j ≤ Nat.size n, n ≤ shortcutStep^[j] n
  intro j cap
  by_cases before : j ≤ H
  · exact odd_prefix_ge a.positive before
  · let b := j-H
    have elapsed : j=b+H := by dsimp [b]; omega
    rw [elapsed,iterate_add_apply,initial]
    by_cases inWindow : b ≤ p
    · exact (Nat.le_mul_of_pos_left _ (by positivity : 0<2^(2*r))).trans (window _ inWindow)
    · let tail := b-p
      have extra : tail ≤ 2*r := by dsimp [tail,b]; omega
      rw [show b=tail+p by dsimp [tail]; omega,iterate_add_apply]
      apply Nat.le_of_mul_le_mul_left (c:=2^(2*r)) _ (by positivity)
      exact (window p le_rfl).trans ((half_bound tail _).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) extra)))


private abbrev row13203 : RequestRay := ⟨561151,497664,1330138,1179648⟩

private theorem row13203_mem : row13203 ∈ paperRequests := by
  change row13203 ∈ initialRequests ++ chunks.flatMap OneFamilyPaperRequestBounds.decodeChunk
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  have ix : 206<chunks.length := by decide +kernel
  refine ⟨chunks[206]!, ?_, ?_⟩
  · rw [getElem!_pos chunks 206 ix]
    exact List.getElem_mem ix
  · have check :
        (OneFamilyPaperRequestBounds.decodeChunk (chunks[206]!))[17]? = some row13203 := by
      decide +kernel
    exact List.mem_of_getElem? check

private theorem drops_false_of_survives (n y fuel : ℕ)
    (survives : ∀ j ≤ fuel, n ≤ shortcutStep^[j] y) : drops n fuel y=false := by
  induction fuel generalizing y with
  | zero =>
    have base : n ≤ y := by simpa using survives 0 (by omega)
    have node : ¬(0<y ∧ y<n) := by omega
    simp [drops,node]
  | succ f ih =>
    have base : n ≤ y := by simpa using survives 0 (by omega)
    have node : ¬(0<y ∧ y<n) := by omega
    have tail : ∀ j ≤ f, n ≤ shortcutStep^[j] (shortcutStep y) := by
      intro j clock
      rw [←iterate_succ_apply]
      exact survives (j+1) (by omega)
    simp [drops,node,ih _ tail]

private theorem size_floor {r w k : ℕ} (a : Profile r w k) :
    2^(height r) ≤ 17+243*k := by
  rw [←a.form]
  exact Nat.le_mul_of_pos_right _ a.positive

private theorem parent_scale (k : ℕ) : 27*parentAt k+2=16*(17+243*k) := by dsimp [parentAt]; omega

private theorem registry_index {r w k : ℕ} (a : Profile r w k) :
    ∃ u, k=9237+8192*u := by
  have h : 13 ≤ height r := by have := a.depth; dsimp [height]; omega
  have dv : 8192∣17+243*k := by
    rw [←a.form]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 h) _
  have mode : 17+243*9237 ≡ 17+243*k [MOD 8192] := by
    have one : 8192∣17+243*9237 := by decide
    exact one.modEq_zero_nat.trans dv.zero_modEq_nat
  have mode' := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 8192 243=1)
    (Nat.ModEq.add_left_cancel' 17 mode)
  have kl : 9237 ≤ k := by
    have strong : (2:ℕ)^24 ≤ 2^(height r) :=
      Nat.pow_le_pow_right (by decide) (by have := a.depth; dsimp [height]; omega)
    have flo := strong.trans (size_floor a)
    norm_num at flo
    omega
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' kl).mp mode'
  exact ⟨u,by omega⟩

theorem genuine_sparse {r w k : ℕ} (a : Profile r w k) : S (parentAt k) := by
  obtain ⟨u,ku⟩ := registry_index a
  have fuel := source_survives a
  have par : parent row13203 u=parentAt k := by dsimp [row13203,parent,parentAt]; omega
  have src : source row13203 u=2^(height r-2)*w-1 := by
    have e : (2:ℕ)^(height r)*w=4*(2^(height r-2)*w) := by
      conv_lhs => rw [show height r=2+(height r-2) by have := a.depth; dsimp [height]; omega,pow_add]
      norm_num
      ring
    have f := a.form
    rw [e,ku] at f
    dsimp [source,row13203]
    omega
  rw [←par]
  apply sparse_of_request row13203_mem (by decide)
  · rw [par]
    dsimp [parentAt]
    omega
  · rw [src]
    exact drops_false_of_survives _ _ _ fuel

private theorem first_upper (k : ℕ) :
    shortcutStep^[2] (9*parentAt k-1)=4*(17+243*k)-1 := by
  have first : shortcutStep (9*parentAt k-1)=134+1944*k := by
    dsimp [parentAt]
    rw [ss_odd _ (by omega)]
    omega
  change shortcutStep (shortcutStep (9*parentAt k-1))=_
  rw [first,ss_even _ (by omega)]
  omega

private theorem first_lower {k : ℕ} (h : 8∣17+243*k) :
    shortcutStep^[7] (parentAt k)=1+(17+243*k)/8 := by
  have mod := Nat.mod_eq_zero_of_dvd h
  have kmod : k%8=5 := by omega
  obtain ⟨u,hu⟩ : ∃ u,k=5+8*u := ⟨k/8,by have := Nat.mod_add_div k 8; omega⟩
  have form : parentAt k=730+2^7*(9*u) := by rw [hu]; dsimp [parentAt]; norm_num; omega
  have ground : shortcutStep^[7] 730=155 := by decide +kernel
  have count : shortcutSlope 7 730=27 := by decide +kernel
  have run : shortcutStep^[7] (730+2^7*(9*u))=155+27*(9*u) := by
    simpa only [ground,count] using (shortcutIterate_add_pow 7 730 (9*u))
  rw [form,run,hu]
  omega

private theorem long_upper_scale {p : ℕ} (large : 64 ≤ p) : 18*1769481*3^p < 4^p := by
  have strong : (18:ℕ)*1769481*3^64 < 4^64 := by decide +kernel
  have eh : 64+(p-64)=p := by omega
  have cube : (3:ℕ)^p=3^64*3^(p-64) := by
    calc _ = 3^(64+(p-64)) := congrArg (fun e : ℕ => (3:ℕ)^e) eh.symm
         _ = _ := pow_add _ _ _
  calc
    _ = (18*1769481*3^64)*3^(p-64) := by rw [cube,←Nat.mul_assoc]
    _ < 4^64*3^(p-64) := Nat.mul_lt_mul_of_pos_right strong (by positivity)
    _ ≤ 4^64*4^(p-64) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [←pow_add,eh]

private theorem price_of_half {B t C : ℕ} (form : 27*B+2=16*t) (cheap : 2*C<t) : C<B := by
  omega

/-- Both physical arms reach strict cash labels. The upper clock is
input-dependent and the lower clock is the fixed 97-step certificate. -/
theorem physical_payment {r w k : ℕ} (a : Profile r w k) :
    let p := height r
    let B := parentAt k
    let lo := shortcutStep^[97] B
    let hi := shortcutStep^[2*p+4] (9*B-1)
    0<lo ∧ 1769481*lo<B ∧ 0<hi ∧ 1769481*hi<B := by
  let p := height r
  let t := 17+243*k
  have wp := a.positive
  have pBig : 93 ≤ p := by have := a.depth; dsimp [p,height]; omega
  have t_eq : t=2^p*w := a.form.symm
  have tPos : 0<t := by omega
  have parentMass := parent_scale k
  change 27*parentAt k+2=16*t at parentMass
  let z := 2^(p-93)*w
  have tForm : t=2^93*z := by
    rw [t_eq]
    dsimp [z]
    conv_lhs => rw [show p=93+(p-93) by omega,pow_add]
    ring
  have zPos : 0<z := by dsimp [z]; positivity
  have exactDiv : t/8=4^45*z := by
    rw [tForm,show (2:ℕ)^93*z=8*(4^45*z) by norm_num <;> ring]
    simp
  have td : 8∣17+243*k := by
    change 8∣t
    rw [tForm]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by decide : 3 ≤ 93)) _
  have lo0 := first_lower td
  change shortcutStep^[7] (parentAt k)=1+t/8 at lo0
  rw [exactDiv] at lo0
  have lowerExit := extend lo0 (pairs 45 z)
  have lowerFee : 1769481*(1+3^45*z)<parentAt k := by
    let A : ℕ := 27*1769481
    let P : ℕ := 3^45
    let D : ℕ := 16*2^93
    have strict : A+2+A*P<D := by decide +kernel
    have arranged : A*(1+P*z)+2 ≤ (A+2+A*P)*z := calc
      _ = (A+2)+(A*P)*z := by ring
      _ ≤ (A+2)*z+(A*P)*z := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ zPos) _
      _ = _ := by ring
    have c : 27*(1769481*(1+3^45*z))+2<27*parentAt k+2 := calc
      _ = A*(1+P*z)+2 := by change 27*(1769481*(1+P*z))+2=(27*1769481)*(1+P*z)+2; ac_rfl
      _ ≤ (A+2+A*P)*z := arranged
      _ < D*z := Nat.mul_lt_mul_of_pos_right strict zPos
      _ = _ := by rw [parentMass,tForm]; change (16*2^93)*z=16*(2^93*z); ac_rfl
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right c)
  obtain ⟨c,cEq⟩ := a.upper
  change 3^(p+2)*w-1=2^p*c at cEq
  have upperValue : 4*(17+243*k)-1=2^(p+2)*w-1 := by
    change 4*t-1=_
    rw [t_eq,pow_add]
    ring
  have up0 := first_upper k
  rw [upperValue] at up0
  have up1 := extend up0 (odd_run (p+2) w a.positive)
  rw [cEq] at up1
  have upperExit := extend up1 (half_run p c)
  have cPos : 0<c := by
    have power : 3 ≤ 3^(p+2) :=
      Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega : 1 ≤ p+2)
    have above : 1<3^(p+2)*w :=
      (by decide : 1<3).trans_le (power.trans (Nat.le_mul_of_pos_right _ a.positive))
    have mulPos : 0<2^p*c := cEq ▸ Nat.sub_pos_of_lt above
    by_contra! none
    have z : c=0 := Nat.eq_zero_of_le_zero none
    simp [z] at mulPos
  have cFee : 1769481*c<parentAt k := by
    apply price_of_half parentMass
    have twice : 2*(1769481*c)<t := by
      apply Nat.lt_of_mul_lt_mul_left (a:=2^p)
      calc
        _ = 2*1769481*(2^p*c) := by ring
        _ ≤ (18*1769481*3^p)*w := by
          rw [←cEq]
          have f : (18:ℕ)*1769481*3^p*w=2*1769481*(3^(p+2)*w) := by
            rw [pow_add]; norm_num <;> ring
          rw [f]
          exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ < 4^p*w := Nat.mul_lt_mul_of_pos_right (long_upper_scale (by omega)) a.positive
        _ = 2^p*t := by rw [t_eq,show (4:ℕ)=2*2 by decide,mul_pow]; ring
    exact twice
  change 0<shortcutStep^[97] (parentAt k) ∧
    1769481*shortcutStep^[97] (parentAt k)<parentAt k ∧
    0<shortcutStep^[2*p+4] (9*parentAt k-1) ∧
    1769481*shortcutStep^[2*p+4] (9*parentAt k-1)<parentAt k
  rw [show 7+2*45=97 by decide] at lowerExit
  rw [show 2+(p+2)+p=2*p+4 by omega] at upperExit
  rw [lowerExit,upperExit]
  exact ⟨by positivity,lowerFee,cPos,cFee⟩


private theorem parent_powers {r w k : ℕ} (a : Profile r w k) :
    2^(height r-1)<parentAt k ∧ parentAt k<2^(18*r) := by
  let p := height r
  let t := 17+243*k
  have hp : 1 ≤ p := by have := a.depth; dsimp [p,height]; omega
  have later := parent_scale k
  change 27*parentAt k+2=16*t at later
  have low : 2*2^(p-1) ≤ t := by
    change 2*2^(p-1) ≤ 17+243*k
    have floor := size_floor a
    change 2^p ≤ 17+243*k at floor
    rw [show p=1+(p-1) by omega,pow_add] at floor
    exact floor
  have powPos : 0<(2:ℕ)^(p-1) := by positivity
  have below : parentAt k<t := by dsimp [t,parentAt]; omega
  have above : t<2^(18*r) := by
    have wLim : w<2^p*3^r := a.range
    have f : 2^p*(2^p*4^r)=2^(18*r) := by
      rw [show (4:ℕ)=(2:ℕ)^2 by decide,←pow_mul]
      rw [show 18*r=p+(p+2*r) by dsimp [p,height]; omega]
      simp only [pow_add]
    calc
      t = 2^p*w := a.form.symm
      _ < 2^p*(2^p*3^r) := Nat.mul_lt_mul_of_pos_left wLim (by positivity)
      _ ≤ 2^p*(2^p*4^r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by decide) _))
      _ = _ := f
  refine ⟨?_,below.trans above⟩
  change 2^(p-1)<parentAt k
  omega

theorem parent_log_bounds {r w k : ℕ} (a : Profile r w k) :
    (height r:ℝ)-1 < Real.logb 2 (parentAt k) ∧
    Real.logb 2 (parentAt k) < 18*(r:ℝ) := by
  have pos : 0<(parentAt k:ℝ) := by dsimp [parentAt]; positivity
  have pPos : 1 ≤ height r := by have := a.depth; dsimp [height]; omega
  obtain ⟨lo,hi⟩ := parent_powers a
  have L : (2:ℝ)^(height r-1)<parentAt k := by exact_mod_cast lo
  have R : (parentAt k:ℝ)<(2:ℝ)^(18*r) := by exact_mod_cast hi
  have l := Real.logb_lt_logb (by norm_num : (1:ℝ)<2) (by positivity) L
  have h := Real.logb_lt_logb (by norm_num : (1:ℝ)<2) pos R
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one,Nat.cast_sub pPos,Nat.cast_one] at l
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one,Nat.cast_mul] at h
  exact ⟨l,by simpa using h⟩

/-- Every affordable first endpoint on this profile requires more than
`log₂(B)/18-5` ordinary forward and inverse steps. -/
theorem first_gate_lower {r w k j m : ℕ} (a : Profile r w k)
    {b : List TriplingMixedIntegerCheckpoint.Letter}
    (walk : TriplingMixedIntegerCheckpoint.Back
      (shortcutStep^[j] (9*parentAt k-1)) b m)
    (funded : TriplingFixedGateTransfer.GatePurchase (parentAt k) m) :
    Real.logb 2 (parentAt k)/18-5<(j+b.length:ℕ) := by
  have rge := a.depth
  have exceed : r-5<j+b.length := by
    by_contra! found
    exact TriplingFirstGateLogBound.no_natural_purchase rge
      (a.form ▸ dvd_mul_right (2^(height r)) w) a.ternary (size_floor a) found walk funded
  have bound : (r:ℝ)-5<(j+b.length:ℕ) := by
    have q : ((r-5:ℕ):ℝ)<(j+b.length:ℕ) := by exact_mod_cast exceed
    rw [Nat.cast_sub (by omega : 5 ≤ r),Nat.cast_ofNat] at q
    exact q
  linarith [(parent_log_bounds a).2]

/-- The explicit upper-arm cash receipt is strictly shorter than
`2 log₂(B)+6`. Both arms satisfy the stricter original cash price. -/
theorem first_gate_upper {r w k : ℕ} (a : Profile r w k) :
    let B := parentAt k
    let j := 2*height r+4
    (j:ℝ)<2*Real.logb 2 B+6 ∧
      TriplingFixedGateTransfer.GatePurchase B (shortcutStep^[j] (9*B-1)) := by
  have bounds := physical_payment a
  obtain ⟨_,_,hiPos,hiCash⟩ := bounds
  constructor
  · have lo := (parent_log_bounds a).1
    change ((2*height r+4:ℕ):ℝ)<2*Real.logb 2 (parentAt k)+6
    simp only [height,parentAt,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at lo ⊢
    linarith only [lo]
  · exact Or.inl (by omega)

/-- The named physical CRT family satisfies the original one-family step. -/
theorem stepOn_crt :
    OneFamilyResidual.StepOn (fun B => ∃ r w k, Profile r w k ∧ B=parentAt k) := by
  intro P hp B _ sb mem below
  obtain ⟨r,w,k,a,rfl⟩ := mem
  obtain ⟨lp,lc,hp',hc⟩ := physical_payment a
  let lo := shortcutStep^[97] (parentAt k)
  let hi := shortcutStep^[2*height r+4] (9*parentAt k-1)
  have lFee : 196609*lo ≤ parentAt k := by change 1769481*lo<parentAt k at lc; omega
  have hFee : 196609*hi ≤ parentAt k := by change 1769481*hi<parentAt k at hc; omega
  have l := OriginalSparseSourceWallet.label_of_sourceWallet hp sb below lp
    (OriginalSparseSourceWallet.sourceWallet_of_fee lFee)
  have h := OriginalSparseSourceWallet.label_of_sourceWallet hp sb below hp'
    (OriginalSparseSourceWallet.sourceWallet_of_fee hFee)
  exact (label_iterate hp 97 _).trans (l.trans (h.symm.trans (label_iterate hp _ _).symm))


private theorem upper_residues {r w k j : ℕ} (a : Profile r w k) (clock : j ≤ r-5) :
    let res := (shortcutStep^[j] (9*parentAt k-1))%128
    res=41 ∨ res=126 ∨ res=127 := by
  let p := height r
  let t := 17+243*k
  have wpos := a.positive
  have hr := a.depth
  have tp : 128∣t := by
    change 128∣17+243*k
    rw [←a.form]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by dsimp [height]; omega : 7 ≤ height r)) _
  obtain ⟨u,tu⟩ := tp
  have mass := parent_scale k
  change 27*parentAt k+2=16*t at mass
  change (shortcutStep^[j] (9*parentAt k-1))%128=41 ∨
    (shortcutStep^[j] (9*parentAt k-1))%128=126 ∨
    (shortcutStep^[j] (9*parentAt k-1))%128=127
  by_cases small : j ≤ 1
  · have opts : j=0 ∨ j=1 := by omega
    rcases opts with rfl|rfl
    · left
      simp only [iterate_zero,id_eq]
      omega
    · right
      left
      change shortcutStep (9*parentAt k-1)%128=126
      have first : shortcutStep (9*parentAt k-1)=8*t-2 := by
        dsimp [parentAt,t]
        rw [ss_odd _ (by omega)]
        omega
      rw [first,tu]
      omega
  · right
    right
    let e := j-2
    have ee : e+2=j := by dsimp [e]; omega
    have rem : 7+e ≤ p+2 := by dsimp [e,p,height]; omega
    let q := 2^(p+2-e)*w
    have qp : 0<q := by dsimp [q]; positivity
    have shift : 4*(17+243*k)=2^e*q := by
      rw [←a.form]
      change 4*(2^p*w)=2^e*(2^(p+2-e)*w)
      have ec : e+(p+2-e)=p+2 := by omega
      conv_rhs => rw [←Nat.mul_assoc,←pow_add,ec,pow_add]
      norm_num <;> ring
    have hit := extend (first_upper k) (b:=e) (z:=3^e*q-1)
      (by rw [shift,odd_run _ _ qp])
    rw [show 2+e=j by omega] at hit
    rw [hit]
    have pd : 128∣q := Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega : 7 ≤ p+2-e)) _
    obtain ⟨z,hz⟩ := pd
    have zp : 0<3^e*q := by positivity
    rw [hz,show (3:ℕ)^e*(128*z)=128*(3^e*z) by ring] at zp ⊢
    omega

private theorem lower_seed_repr {r w k : ℕ} (a : Profile r w k) :
    ∃ u, parentAt k=3034+8192*u := by
  have ph : 13 ≤ height r := by have := a.depth; dsimp [height]; omega
  have D : 8192∣17+243*k := by
    rw [←a.form]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 ph) _
  have m : 8192∣(2+27*parentAt k) := by
    rw [Nat.add_comm,parent_scale]
    exact dvd_mul_of_dvd_right D _
  have hl : 8192∣2+27*3034 := by decide
  have eq := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 8192 27=1)
    (Nat.ModEq.add_left_cancel' 2 (hl.modEq_zero_nat.trans m.zero_modEq_nat))
  have large : 3034 ≤ parentAt k := by
    obtain ⟨u,h⟩ := registry_index a
    dsimp [parentAt]
    omega
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' large).mp eq
  exact ⟨z,by omega⟩

private theorem lower_residue_excludes {r w k i : ℕ} (a : Profile r w k) (clock : i ≤ r-5) :
    let res := (shortcutStep^[i] (parentAt k))%128
    res≠41 ∧ res≠126 ∧ res≠127 := by
  let p := height r
  let t := 17+243*k
  have h := a.depth
  have wp := a.positive
  change (shortcutStep^[i] (parentAt k))%128≠41 ∧
    (shortcutStep^[i] (parentAt k))%128≠126 ∧
    (shortcutStep^[i] (parentAt k))%128≠127
  by_cases small : i ≤ 6
  · obtain ⟨u,hu⟩ := lower_seed_repr a
    have fg : (2:ℕ)^i*(2^(13-i)*u)=8192*u := by
      rw [←Nat.mul_assoc,←pow_add,show i+(13-i)=13 by omega]
      rfl
    have shift := shortcutIterate_add_pow i 3034 (2^(13-i)*u)
    rw [fg] at shift
    rw [hu,shift]
    have pd : 128∣2^(13-i)*u :=
      Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega : 7 ≤ 13-i)) _
    obtain ⟨z,hz⟩ := pd
    rw [hz,show shortcutSlope i 3034*(128*z)=128*(shortcutSlope i 3034*z) by ring]
    have cases : ∀ j : Fin 7,
        (shortcutStep^[j.val] 3034)%128≠41 ∧
        (shortcutStep^[j.val] 3034)%128≠126 ∧
        (shortcutStep^[j.val] 3034)%128≠127 := by decide +kernel
    have relevant := cases ⟨i,by omega⟩
    change (shortcutStep^[i] 3034)%128≠41 ∧
      (shortcutStep^[i] 3034)%128≠126 ∧
      (shortcutStep^[i] 3034)%128≠127 at relevant
    omega
  · let n := (i-7)/2
    let e := (i-7)%2
    have elapsed : i=e+(7+2*n) := by dsimp [n,e]; omega
    have ample : 8+2*n ≤ p-3 := by dsimp [n,p,height]; omega
    have dt : 8∣17+243*k := by
      rw [←a.form]
      exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by dsimp [height]; omega : 3 ≤ height r)) _
    have tdiv : t/8=2^(p-3)*w := by
      have fine : (2:ℕ)^p*w=8*(2^(p-3)*w) := by
        conv_lhs => rw [show p=3+(p-3) by omega,pow_add]
        norm_num <;> ring
      rw [show t=2^p*w from a.form.symm,fine]
      simp
    let q := 2^(p-3-2*n)*w
    have split : 2^(p-3)*w=4^n*q := by
      change 2^(p-3)*w=4^n*(2^(p-3-2*n)*w)
      have qe : 2*n+(p-3-2*n)=p-3 := by omega
      rw [show (4:ℕ)=2^2 by decide,←pow_mul,←Nat.mul_assoc,←pow_add,qe]
    have first := first_lower dt
    change shortcutStep^[7] (parentAt k)=1+t/8 at first
    rw [tdiv,split] at first
    have second := extend first (pairs n q)
    rw [elapsed,iterate_add_apply,second]
    have qd : 256∣q := Nat.dvd_mul_right_of_dvd
      (Nat.pow_dvd_pow 2 (by omega : 8 ≤ p-3-2*n)) _
    obtain ⟨z,hz⟩ := qd
    rw [hz,show (3:ℕ)^n*(256*z)=256*(3^n*z) by ring]
    have es : e=0 ∨ e=1 := by dsimp [e]; omega
    rcases es with eq|eq
    · rw [eq,iterate_zero,id_eq]
      omega
    · rw [eq,iterate_one,ss_odd _ (by omega)]
      omega

/-- The two physical arms also have no direct ordinary meeting in the
same finite window, with independent clocks on the two arms. -/
theorem no_early_meeting {r w k i j : ℕ} (a : Profile r w k)
    (hi : i ≤ r-5) (hj : j ≤ r-5) :
    shortcutStep^[i] (parentAt k)≠shortcutStep^[j] (9*parentAt k-1) := by
  intro same
  have lower := lower_residue_excludes a hi
  have upper := upper_residues a hj
  rw [same] at lower
  rcases upper with a|b|c
  · exact lower.1 a
  · exact lower.2.1 b
  · exact lower.2.2 c

/-- At each depth the explicit CRT parent lies in the genuine sparse set
and realizes both sides of the logarithmic first-gate estimate. -/
theorem logarithmic_paid_family {r : ℕ} (depth : 40 ≤ r) :
    ∃ w k, Profile r w k ∧ S (parentAt k) ∧
      (∀ j (b : List TriplingMixedIntegerCheckpoint.Letter) m,
        TriplingMixedIntegerCheckpoint.Back
          (shortcutStep^[j] (9*parentAt k-1)) b m →
        TriplingFixedGateTransfer.GatePurchase (parentAt k) m →
        Real.logb 2 (parentAt k)/18-5<(j+b.length:ℕ)) ∧
      (((2*height r+4:ℕ):ℝ)<2*Real.logb 2 (parentAt k)+6 ∧
        TriplingFixedGateTransfer.GatePurchase (parentAt k)
          (shortcutStep^[2*height r+4] (9*parentAt k-1))) := by
  obtain ⟨w,k,a⟩ := choose_profile depth
  exact ⟨w,k,a,genuine_sparse a,fun _ _ _ walk funded => first_gate_lower a walk funded,
    first_gate_upper a⟩

#print axioms choose_profile
#print axioms source_survives
#print axioms genuine_sparse
#print axioms physical_payment
#print axioms parent_log_bounds
#print axioms first_gate_lower
#print axioms first_gate_upper
#print axioms stepOn_crt
#print axioms no_early_meeting
#print axioms logarithmic_paid_family

end CollatzConjecture.TriplingFirstGateSharp

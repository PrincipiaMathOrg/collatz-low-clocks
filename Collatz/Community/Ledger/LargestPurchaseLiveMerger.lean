import Collatz.Community.Ledger.TowerPurchaseRows0
import Collatz.Community.Ledger.ShortCanonicalTowerChart
import Mathlib.NumberTheory.PowModTotient
import Mathlib.Data.Nat.Size

/-! # A live merger at the largest purchase of request 15651

This reuses Michael Cole’s paper request and price certificate in TowerPurchaseRows0
and the original Below consumer TowerPurchaseCore.row_sound. DreamingOfClouds
identified the application of ShortCanonicalTowerChart.finish to the table.
Here the selected physical row has full-horizon survival at cofinally many of
those first meetings.
-/
namespace CollatzConjecture.LargestPurchaseLiveMerger

open Function TowerPurchaseCore
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V label_iterate)
open TriplingOneFamilySparseRequests (drops Q)
open TriplingProfile214ThickOriginalS (odd_run_endpoint odd_run_survives worst_halvings)

def selected : Row :=
  ⟨259590,746496,0x2422222224222442447133,[],true,15651,6512089258,4831838208,
    0x11111111133111131111313313313,[],12,0,3,2148742,1594323⟩

def source (t : ℕ) : ℕ := 4024347+2985984*t
def crest (t : ℕ) : ℕ := 2148743+1594323*t
def purchase (t : ℕ) : ℕ := 6512089258+4831838208*t

private theorem selected_checked : rowOK selected=true :=
  List.all_eq_true.mp TowerPurchaseRows0.rows_ok _ (List.mem_of_getElem?
    (rfl : TowerPurchaseRows0.rows[0]?=some selected))

private theorem sparse_of_checked {e : Row} (ok : rowOK e=true) {t : ℕ}
    (live : Live (e.sA+e.sS*t)) : S (e.Ba+e.Bs*t) := by
  unfold rowOK at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨cB,hBs⟩,hBm⟩,hBs144⟩,_⟩,_⟩,_⟩ := ok
  exact (S_of_canon cB hBs hBm hBs144 live).2

private theorem source_prefix (t i : ℕ) (hi : i≤ 12) :
    source t≤ shortcutStep^[i] (source t) := by
  have facts : ∀ i : Fin 13, (2:ℕ)^i.val ∣ 2985984 ∧
      4024347≤ shortcutStep^[i.val] 4024347 ∧
      (2:ℕ)^i.val≤ shortcutSlope i.val 4024347 := by decide +kernel
  obtain ⟨hd,base,sl⟩ := facts ⟨i,by omega⟩
  obtain ⟨v,hv⟩ := hd
  change 2985984=2^i*v at hv
  unfold source
  rw [show 4024347+2985984*t=4024347+2^i*(v*t) by rw [hv];ring,
    shortcutIterate_add_pow]
  exact Nat.add_le_add base (Nat.mul_le_mul_right _ sl)

theorem source_strip (t : ℕ) : shortcutStep^[12] (source t)=3*crest t-1 := by
  rw [show source t=4024347+2^12*(729*t) by unfold source;ring,
    shortcutIterate_add_pow,show shortcutStep^[12] 4024347=6446228 by decide,
    show shortcutSlope 12 4024347=6561 by decide]
  unfold crest
  omega

private theorem drops_false :
    ∀ (N f x : ℕ), (∀ i≤ f, N≤ shortcutStep^[i] x) → drops N f x=false
  | N, 0, x, h => by
      have h0 := h 0 le_rfl
      simp only [drops,decide_eq_false_iff_not,not_and,not_lt]
      exact fun _ => h0
  | N,f+1,x,h => by
      have h0 := h 0 (Nat.zero_le _)
      have rest := drops_false N f (shortcutStep x) (fun i hi => by
        have := h (i+1) (by omega)
        rwa [iterate_succ_apply] at this)
      simp only [drops,rest,Bool.or_false,decide_eq_false_iff_not,not_and,not_lt]
      exact fun _ => h0

/-- A safe head followed by a same-cofactor odd run keeps the exact full
source horizon live when the exit can pay for the remaining halvings. -/
theorem live_of_odd_run {n k h a d : ℕ} (ap : 0< a)
    (safe : ∀ i≤ k, n≤ shortcutStep^[i] n)
    (head : shortcutStep^[k] n=2^h*a-1) (size : Nat.size n≤ k+h+d)
    (reserve : 2^d*n≤ 3^h*a-1) : Live n := by
  apply drops_false
  have lower : n≤ 2^h*a-1 := head ▸ safe k le_rfl
  have last : shortcutStep^[h+k] n=3^h*a-1 := by
    rw [iterate_add_apply,head,odd_run_endpoint h a ap]
  intro i hi
  by_cases short : i≤ k
  · exact safe i short
  by_cases mid : i≤ h+k
  · have jh : i-k≤ h := by omega
    have out := odd_run_survives h a ap (i-k) jh
    calc
      n ≤ 2^h*a-1 := lower
      _ ≤ shortcutStep^[i-k] (2^h*a-1) := out
      _ = _ := by rw [←head,←iterate_add_apply,show i-k+k=i by omega]
  · let j := i-(h+k)
    have jd : j≤ d := by dsimp [j];omega
    have rest := worst_halvings (3^h*a-1) j
    have pow : (2:ℕ)^j≤ 2^d := Nat.pow_le_pow_right (by decide) jd
    have out := reserve.trans (rest.trans (Nat.mul_le_mul_right _ pow))
    rw [show i=j+(h+k) by dsimp [j];omega,iterate_add_apply,last]
    exact Nat.le_of_mul_le_mul_left out (by positivity)

private theorem reserve_growth (h : ℕ) (hh : 24≤ h) : (2:ℕ)^(h+15)≤ 3^(h+1) := by
  induction h,hh using Nat.le_induction with
  | base => norm_num
  | succ h _ ih =>
    have l : (2:ℕ)^(h+1+15)=2^(h+15)*2 := by rw [show h+1+15=(h+15)+1 by omega,pow_succ]
    rw [l,show (3:ℕ)^(h+1+1)=3^(h+1)*3 by exact pow_succ _ _]
    exact Nat.mul_le_mul ih (show (2:ℕ)≤ 3 by decide)

private theorem size_bound {h t : ℕ} (ht : t< 2^(h+3)) : Nat.size (source t)≤ h+26 := by
  apply Nat.size_le.mpr
  have tp : 0< (2:ℕ)^(h+3) := by positivity
  have left : 4024347≤ 2^22*2^(h+3) :=
    (show 4024347≤ 2^22 by decide).trans (Nat.le_mul_of_pos_right _ tp)
  have right : 2985984*t< 2^22*2^(h+3) :=
    (Nat.mul_le_mul_right t (show 2985984≤ 2^22 by decide)).trans_lt
      (Nat.mul_lt_mul_of_pos_left ht (by decide))
  unfold source
  calc
    _ < 2^22*2^(h+3)+2^22*2^(h+3) := Nat.add_lt_add_of_le_of_lt left right
    _ = 2^(h+26) := by rw [show h+26=22+(h+3)+1 by omega,pow_succ,pow_add];ring

theorem source_live {h t w : ℕ} (deep : 24≤ h) (ht : t< 2^(h+3))
    (wp : 0< w) (form : crest t=2^h*w) : Live (source t) := by
  have head : shortcutStep^[12] (source t)=2^h*(3*w)-1 := by
    rw [source_strip,form,show 3*(2^h*w)=2^h*(3*w) by ring]
  have cmp : source t+1≤ 2*crest t := by unfold source crest;omega
  have reserve : 2^14*source t≤ 3^h*(3*w)-1 := by
    have m := Nat.mul_le_mul_left (2^14) cmp
    rw [form,show (2:ℕ)^14*(2*(2^h*w))=2^(h+15)*w by rw [pow_add];ring] at m
    have r := Nat.mul_le_mul_right w (reserve_growth h deep)
    rw [pow_succ 3 h,show 3^h*3*w=3^h*(3*w) by ring] at r
    have big := m.trans r
    rw [Nat.mul_add] at big
    omega
  exact live_of_odd_run (by omega) (source_prefix t) head (by have := size_bound ht;omega) reserve

/-- Any odd-stride affine crest admits a prescribed exact height and free
terminal phase. The representative is small enough for a horizon bound. -/
theorem phase_address (a b h : ℕ) (bo : Odd b) :
    ∃ t w, 2^(h+2)≤ t ∧ t< 2^(h+3) ∧ 0< w ∧ Odd w ∧
      a+b*t=2^h*w ∧ (3^h*w)%4=3 := by
  let p := (3:ℕ)^h%4
  have op : Odd ((3:ℕ)^h) := (by decide : Odd (3:ℕ)).pow
  have p13 : p=1 ∨ p=3 := by have := Nat.odd_iff.mp op; dsimp [p];omega
  let s : ℕ := if p=1 then 3 else 1
  have so : Odd s := by unfold s;split <;> decide
  have endphase : ((3:ℕ)^h*s)%4=3 := by
    rw [Nat.mul_mod]
    change (p*(s%4))%4=3
    rcases p13 with x|x <;> simp [s,x]
  let M : ℕ := 2^(h+2)
  let R : ℕ := 2^h*s
  have mp : 0< M := by dsimp [M];positivity
  have cop : b.Coprime M := bo.coprime_two_right.pow_right _
  have unit := Nat.ModEq.pow_totient cop
  obtain ⟨k,hk⟩ : ∃ k, Nat.totient M=k+1 :=
    ⟨Nat.totient M-1,by have := Nat.totient_pos.mpr mp;omega⟩
  rw [hk] at unit
  let z := M-a%M+R
  let r := (b^k*z)%M
  let t := M+r
  have rm : r< M := Nat.mod_lt _ mp
  have addr : t ≡ b^k*z [MOD M] := by
    change M+r ≡ b^k*z [MOD M]
    rw [show M+r=1*M+r by ring,Nat.mul_modulus_add_modEq_iff]
    exact Nat.mod_modEq _ _
  have shift : b*t ≡ z [MOD M] := by
    calc
      b*t ≡ b*(b^k*z) [MOD M] := addr.mul_left b
      _ = b^(k+1)*z := by rw [pow_succ];ring
      _ ≡ 1*z [MOD M] := unit.mul_right z
      _ = z := one_mul _
  have hit : a+b*t ≡ R [MOD M] := by
    have sum : a%M+z=M+R := by dsimp [z];have := Nat.mod_lt a mp;omega
    calc
      a+b*t ≡ a+z [MOD M] := shift.add_left a
      _ ≡ a%M+z [MOD M] := (Nat.mod_modEq a M).symm.add_right z
      _ = M+R := sum
      _ ≡ R [MOD M] := by rw [show M+R=1*M+R by ring,Nat.mul_modulus_add_modEq_iff]
  have md : 2^h ∣ M := by dsimp [M];rw [pow_add];exact dvd_mul_right _ _
  have hd : 2^h ∣ (a+b*t) := Nat.modEq_zero_iff_dvd.mp
    ((hit.of_dvd md).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  obtain ⟨w,hw⟩ := hd
  have wm : w ≡ s [MOD 4] := by
    have fmt : M=2^h*4 := by dsimp [M];rw [pow_add];rfl
    have hh := hit
    rw [fmt,hw] at hh
    exact Nat.ModEq.mul_left_cancel' (by positivity : (2:ℕ)^h≠0) hh
  have wo : Odd w := by
    apply Nat.odd_iff.mpr
    have odd_s : s ≡ 1 [MOD 2] := Nat.odd_iff.mp so
    exact (wm.of_dvd (by decide : 2∣4)).trans odd_s
  have wp : 0< w := by obtain ⟨j,hj⟩ := wo;omega
  have endmod : 3^h*s ≡ 3 [MOD 4] := endphase
  have phase := (wm.mul_left (3^h)).trans endmod
  refine ⟨t,w,by dsimp [t,M];omega,?_,wp,wo,hw,phase⟩
  rw [show h+3=h+2+1 by omega,pow_succ]
  change M+r< M*2
  omega

/-- The original checked largest purchase is paid at cofinally many
live physical indices, with the exact first synchronized tower clock. -/
theorem live_merger_at_height {h : ℕ} (deep : 24≤ h) :
    ∃ t w, 2^(h+2)≤ t ∧ t< 2^(h+3) ∧ Odd w ∧ crest t=2^h*w ∧
      Live (source t) ∧ S (purchase t) ∧
      TowerClockChart.FirstPair (3*crest t-1) (crest t-1) (h+2) ((3*(3^h*w)-1)/4) ∧
      (∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith V P (purchase t) → Q P (purchase t)) := by
  obtain ⟨t,w,lo,hi,wp,wo,form,phase⟩ := phase_address 2148743 1594323 h (by decide)
  change crest t=2^h*w at form
  have live := source_live deep hi wp form
  have pair : TowerClockChart.FirstPair (3*crest t-1) (crest t-1) (h+2) ((3*(3^h*w)-1)/4) := by
    have eq : 3*crest t-1=2^h*(3*w)-1 := by rw [form,show 3*(2^h*w)=2^h*(3*w) by ring]
    have eq' : crest t-1=2^h*w-1 := by rw [form]
    simpa only [Nat.add_zero] using ShortCanonicalTowerChart.finish
      (x:=3*crest t-1) (y:=crest t-1) (p:=0) wp eq eq' phase
  refine ⟨t,w,lo,hi,wo,form,live,sparse_of_checked selected_checked live,pair,?_⟩
  intro P hp below
  have comparison := row_sound hp selected_checked t live below
  have crest_eq : selected.za + selected.zs*t + 1 = crest t := by
    change 2148742 + 1594323*t + 1 = 2148743 + 1594323*t
    omega
  rw [crest_eq] at comparison
  apply comparison.mpr
  have lower := label_iterate hp (h+2) (crest t-1)
  have upper := label_iterate hp (h+2) (3*crest t-1)
  rw [pair.upper] at lower
  rw [pair.lower] at upper
  exact lower.trans upper.symm

/-- Live paid instances of the original row occur above every physical index. -/
theorem cofinal_live_mergers (B₀ : ℕ) :
    ∃ h t w, 24≤ h ∧ B₀< purchase t ∧ Odd w ∧ crest t=2^h*w ∧
      Live (source t) ∧ S (purchase t) ∧
      TowerClockChart.FirstPair (3*crest t-1) (crest t-1) (h+2) ((3*(3^h*w)-1)/4) ∧
      (∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith V P (purchase t) → Q P (purchase t)) := by
  let h := B₀+24
  have deep : 24≤ h := by dsimp [h];omega
  obtain ⟨t,w,lo,_,odd,form,live,sparse,first,paid⟩ := live_merger_at_height deep
  have bnd : B₀< 2^(h+2) :=
    (show B₀≤ h+2 by dsimp [h];omega).trans_lt Nat.lt_two_pow_self
  refine ⟨h,t,w,deep,?_,odd,form,live,sparse,first,paid⟩
  have bt := bnd.trans_le lo
  unfold purchase
  omega

#print axioms live_of_odd_run
#print axioms phase_address
#print axioms cofinal_live_mergers
end CollatzConjecture.LargestPurchaseLiveMerger

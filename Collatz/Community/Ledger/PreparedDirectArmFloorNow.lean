import Collatz.Community.Ledger.PreparedLowerDyadicOrderNow
import Collatz.Community.Ledger.PreparedSharedDonorClockNow

namespace CollatzConjecture.PreparedDirectArmFloorNow
open Function
open PreparedMersenneClockSync (scaled_bounds close_powers)
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

def lower (t : ℕ) : ℕ := 3^(808+66*t)-1
def upper (t : ℕ) : ℕ := 3^(517+42*t)-17
def gap (t : ℕ) : ℕ := 291+24*t

private theorem exp_le (a m n : ℕ) (ha : 1≤a) (h : m≤n) :
    a^m≤a^n := by
  exact Nat.pow_le_pow_right ha h

private theorem cancel_clock (u v i j M : ℕ) (hi : i≤M) (hj : j≤M)
    (hM : M=max i j) (eq : (2:ℕ)^(M-i)*3^u=2^(M-j)*3^v) : i=j ∧ u=v := by
  have odd (n : ℕ) : (3:ℕ)^n%2=1 :=
    Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
  have even (r s : ℕ) (hr : 0<r) : (2:ℕ)^r*3^s%2=0 := by
    obtain ⟨k,hk⟩ : ∃ k, r=k+1 := ⟨r-1,by omega⟩
    rw [hk,pow_succ]
    rw [show (2:ℕ)^k*2*3^s=2*(2^k*3^s) by ring]
    omega
  have hij : i=j := by
    rcases lt_trichotomy i j with h|h|h
    · have hm : M=j := hM.trans (max_eq_right h.le)
      have he := even (M-i) u (by omega)
      rw [eq,hm,Nat.sub_self,pow_zero,one_mul,odd] at he
      omega
    · exact h
    · have hm : M=i := hM.trans (max_eq_left h.le)
      have he := even (M-j) v (by omega)
      rw [←eq,hm,Nat.sub_self,pow_zero,one_mul,odd] at he
      omega
  subst j
  have hm : M=i := by simpa using hM
  rw [hm,Nat.sub_self,pow_zero,one_mul,one_mul] at eq
  exact ⟨rfl,Nat.pow_right_injective (by decide : 2≤(3:ℕ)) eq⟩

/-- Independent prepared arm contact synchronizes throughout the
large bare-power wedge, despite unequal initial ternary exponents. -/
theorem direct_sync (t I J : ℕ) (room : max I J+3≤517+42*t)
    (hit : shortcutStep^[I] (lower t)=shortcutStep^[J] (upper t)) :
    I=J ∧ shortcutOddCount J (upper t)=gap t+shortcutOddCount I (lower t) := by
  let M := max I J
  let p := 808+66*t
  let b := 517+42*t
  let u := p+shortcutOddCount I (lower t)
  let v := b+shortcutOddCount J (upper t)
  let z := shortcutStep^[J] (upper t)
  let A := (2:ℕ)^(M-I)*3^u
  let D := (2:ℕ)^(M-J)*3^v
  have hp : 1≤(3:ℕ)^p := by
    have hpos : 0<(3:ℕ)^p := by positivity
    omega
  have hb : 17≤(3:ℕ)^b :=
    (by decide : (17:ℕ)≤3^3).trans (exp_le 3 3 b (by decide) (by dsimp [b];omega))
  obtain ⟨al,au⟩ := scaled_bounds p 1 I M z hp (le_max_left _ _) hit
  obtain ⟨dl,du⟩ := scaled_bounds b 17 J M z hb (le_max_right _ _) rfl
  change 2^M*z≤A+3^M at al
  change A≤2^M*z+1*3^M at au
  change 2^M*z≤D+3^M at dl
  change D≤2^M*z+17*3^M at du
  have h1 : A≤D+18*3^M := by omega
  have h2 : D≤A+18*3^M := by omega
  have er : (18:ℕ)*3^M<3^(M+3) := by
    rw [pow_add]
    norm_num
    have hz : 0<(3:ℕ)^M := by positivity
    omega
  have gu : 18*(3:ℕ)^M<3^u := er.trans_le (exp_le 3 _ _ (by decide) (by dsimp [u,p,M] at *;omega))
  have gv : 18*(3:ℕ)^M<3^v := er.trans_le (exp_le 3 _ _ (by decide) (by dsimp [v,b,M] at *;omega))
  have eq := close_powers u v (2^(M-I)) (2^(M-J)) (18*3^M) gu gv h1 h2
  obtain ⟨hi,he⟩ := cancel_clock u v I J M (le_max_left _ _) (le_max_right _ _) rfl eq
  dsimp [u,v,p,b] at he
  exact ⟨hi,by unfold gap;omega⟩

/-- Five upper even ticks are necessary whenever the arm leading
exponents match at an equal-clock contact. -/
theorem direct_even_budget (t M : ℕ)
    (counts : shortcutOddCount M (upper t)=gap t+shortcutOddCount M (lower t))
    (hit : shortcutStep^[M] (lower t)=shortcutStep^[M] (upper t)) :
    5≤M-shortcutOddCount M (upper t) := by
  let o := shortcutOddCount M (upper t)
  let q := shortcutOddCount M (lower t)
  let E := M-o
  let b := 517+42*t
  let p := 808+66*t
  let z := shortcutStep^[M] (upper t)
  have hb : 17≤(3:ℕ)^b :=
    (by decide : (17:ℕ)≤3^3).trans (exp_le 3 3 b (by decide) (by dsimp [b];omega))
  have hp : 1≤(3:ℕ)^p := by
    have hpos : 0<(3:ℕ)^p := by positivity
    omega
  have hL : lower t+1=3^p := by unfold lower;dsimp [p] at *;omega
  have hU : upper t+17=3^b := by unfold upper;dsimp [b] at *;omega
  have same : (3:ℕ)^(p+q)=3^(b+o) := by
    congr 1
    dsimp [p,b,o,q]
    unfold gap at counts
    omega
  have lowerLead : 3^q*lower t+3^q=3^ (p+q) := by
    calc
      _ = 3^q*(lower t+1) := by ring
      _ = _ := by rw [hL,pow_add];ring
  have upperLead : 3^o*upper t+17*3^o=(3:ℕ)^(b+o) := by
    rw [show 17*3^o=3^o*17 by ring,←Nat.mul_add,hU,pow_add]
    ring
  have low := shortcutSlope_mul_le_shortcutIterate M (lower t)
  rw [shortcutSlope_eq_three_pow,hit] at low
  change 3^q*lower t≤2^M*z at low
  have high := DirectCountSensitiveCarry.carry M (upper t)
  change 2^M*(z+1)≤3^o*(upper t+2^E) at high
  simp only [Nat.mul_add,Nat.mul_one] at high
  have hBudget : 17*(3:ℕ)^o+2^M≤3^q+3^o*2^E := by omega
  have hq : (3:ℕ)^q≤3^o := exp_le 3 _ _ (by decide) (by dsimp [q,o];omega)
  change 5≤E
  by_contra! hn
  have h2 : (2:ℕ)^E≤16 :=
    (exp_le 2 E 4 (by decide) (by omega)).trans (by decide)
  have hm := Nat.mul_le_mul_left ((3:ℕ)^o) h2
  have pos : 0<(2:ℕ)^M := by positivity
  omega

private theorem half_exponent_small (t : ℕ) : 404+33*t<(2:ℕ)^(9+t) := by
  induction t with
  | zero => decide
  | succ t ih =>
    have h : 512≤(2:ℕ)^(9+t) := (by decide : 512≤(2:ℕ)^9).trans (exp_le 2 _ _ (by decide) (by omega))
    rw [show 9+(t+1)=9+t+1 by omega,pow_succ]
    omega

/-- Unconditional independent prepared-arm floor. No conjectural
termination assumption and no fixed donor family enters this statement. -/
theorem direct_floor (t I J : ℕ)
    (hit : shortcutStep^[I] (lower t)=shortcutStep^[J] (upper t)) :
    297+24*t ≤ max I J := by
  by_contra! hn
  have room : max I J+3≤517+42*t := by omega
  obtain ⟨hc,hcount⟩ := direct_sync t I J room hit
  subst J
  have hcap : I < 297+24*t := by simpa using hn
  have hoc := shortcutOddCount_le I (upper t)
  have he := direct_even_budget t I hcount hit
  have hodd : 0<shortcutOddCount I (lower t) := by
    by_contra! h0
    have hz : shortcutOddCount I (lower t)=0 := by omega
    have hs := PreparedDownshiftEvenBudgetNow.zero_odd_scale I (lower t) hz
    have hp : 1≤(3:ℕ)^(808+66*t) := by
      have hp0 : 0<(3:ℕ)^(808+66*t) := by positivity
      omega
    unfold lower at hs
    have hrep : (3:ℕ)^(808+66*t)=1+2^I*shortcutStep^[I] (lower t) := by
      unfold lower
      omega
    have hI : I=I-3+3 := by unfold gap at hcount;omega
    have hrep' : ∃ z : ℤ, (3:ℤ)^(808+66*t)=1+2^(I-3+3)*z := by
      refine ⟨(shortcutStep^[I] (lower t):ℤ),?_⟩
      rw [←hI]
      exact_mod_cast hrep
    have hm := (PreparedLowerDyadicOrderNow.lower_order t (I-3)).1 hrep'
    have hpow : (2:ℕ)^(9+t)≤2^(I-3) :=
      exp_le 2 _ _ (by decide) (by unfold gap at hcount;omega)
    have hsmall := (half_exponent_small t).trans_le hpow
    rw [Nat.mod_eq_of_lt hsmall] at hm
    omega
  unfold gap at hcount
  omega

private theorem pad {x y H K : ℕ} (hk : H≤K)
    (hit : shortcutStep^[H] x=shortcutStep^[H] y) :
    shortcutStep^[K] x=shortcutStep^[K] y := by
  rw [show K=K-H+H by omega,iterate_add_apply,iterate_add_apply,hit]

theorem shared_floor (t hL hU HL JL HU JU M : ℕ)
    (capL : max HL JL≤M) (capU : max HU JU≤M)
    (same : hL+hL%2=hU+hU%2)
    (lo : shortcutStep^[HL] (lower t)=shortcutStep^[JL] (3^hL-1))
    (hi : shortcutStep^[HU] (upper t)=shortcutStep^[JU] (3^hU-1)) :
    297+24*t≤M := by
  by_contra! hn
  have wl : 49*max HL JL≤24180+1980*t := by omega
  have wu : 49*max HU JU≤15420+1260*t := by omega
  obtain ⟨hcL,_,_,_,_⟩ := PreparedMersenneClockSync.pure_lower t hL HL JL wl lo
  obtain ⟨hcU,_,_,_,_⟩ := PreparedMersenneClockSync.pure_upper t hU HU JU wu hi
  subst JL
  subst JU
  let K := max 2 M
  have cL : HL≤K := by dsimp [K];simp at capL;omega
  have cU : HU≤K := by dsimp [K];simp at capU;omega
  have l := pad cL lo
  have u := pad cU hi
  have adj (h : ℕ) :
      shortcutStep^[K] (3^h-1)=shortcutStep^[K] (3^(h+h%2)-1) := by
    by_cases ho : h%2=1
    · rw [ho]
      exact PureMersenneUpperDonor.adjacent K h (le_max_left _ _) ho
    · have hz : h%2=0 := by omega
      simp [hz]
  have eq : shortcutStep^[K] (lower t)=shortcutStep^[K] (upper t) := by
    rw [l,u,adj hL,adj hU,same]
  have hf := direct_floor t K K eq
  simp only [max_self] at hf
  dsimp [K] at hf
  omega

open PureIntegerRelayTail (a B)

/-- Even when the donors are entirely arbitrary, an equal-clock
intersection of the original two arms has this mandatory floor. -/
theorem original_floor (t H : ℕ)
    (hit : shortcutStep^[H] (B t)=shortcutStep^[H] (9*B t-1)) :
    1109+90*t≤H := by
  let K := max H (a t)
  have h := pad (le_max_left H (a t)) hit
  change shortcutStep^[K] (B t) = shortcutStep^[K] (9*B t-1) at h
  have hk : K=K-a t+a t := by dsimp [K];omega
  rw [hk,iterate_add_apply,iterate_add_apply,
    PurePreparedLowerAnyClock.lower_exit,PureUpperMersenneEntry.upper_exit] at h
  have ha : a t-4=808+66*t := by unfold a;omega
  rw [ha] at h
  change shortcutStep^[K-a t] (lower t) = shortcutStep^[K-a t] (upper t) at h
  have hf := direct_floor t (K-a t) (K-a t) h
  simp only [max_self] at hf
  dsimp [K] at hf
  unfold a at hf
  omega

#print axioms direct_sync
#print axioms direct_even_budget
#print axioms direct_floor
#print axioms shared_floor
#print axioms original_floor
end CollatzConjecture.PreparedDirectArmFloorNow

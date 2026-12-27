import Collatz.Community.Ledger.LiftedRivalWitness

/-! Exact binary pruning with verified inverse witnesses and a finite
exception list on n. The time on the competing path is arbitrary. -/
namespace CollatzConjecture.RivalResidues
open Function Finset CommonContinuation ExactArrival ParityGainSum
open TwoNeighborWinners BinaryRivalCertificate EndpointNeighbor OptimalEndpoint
open LiftedRivalWitness
open private exact_coin proper cover advance from Collatz.Community.Ledger.BinaryRivalCertificate
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 40000
noncomputable section

def banned (i x a y b : ℕ) : Bool :=
  decide (3^a < 2^i ∨ 3^b < 2^i) || veto i x a || veto i y b

def explore (exc : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,i,z,x,a,y,b,p,q =>
    banned i x a y b || decide (p ≤ q+coin i a+3*coin i b) || exc z
  | r+1,i,z,x,a,y,b,p,q =>
    if banned i x a y b || decide (p+coin i a+bank (i+1) r ≤ q+3*coin i b) then true else
    let u := x+3^a
    let v := y+3^b
    let l := p+coin i a
    let g := q+coin i b
    explore exc r (i+1) z (step x) (a+x%2) (step y) (b+y%2) l g &&
      explore exc r (i+1) (z+2^i) (step u) (a+u%2) (step v) (b+v%2) l g

def checked (exc : ℕ → Bool) (d h : ℕ) :=
  explore exc h 0 0 0 0 d 0 0 (4*d*3^101)

private theorem sound (n m h j : ℕ) (exc : ℕ → Bool)
    (hn : 2^20 ≤ n) (hh : 2 ≤ h) (hu : h ≤ 101)
    (hm : n < m) (he : shortcutStep^[h] n = shortcutStep^[j] m) (hw : Wins m j)
    (hs : Secure n h) (hs' : Secure m h)
    (ng : ∀ i ≤ h,1≤gain i n) (mg : ∀ i ≤ h,1≤gain i m)
    {r i z x a y b p q t : ℕ} (hr : i+r=h) (hz : z<2^i) (nz : n=z+2^i*t)
    (pn : Path n i x a t) (pm : Path m i y b t)
    (hp : (p:ℝ) = weight i n*3^101)
    (hq : (q:ℝ) = weight i m*3^101 + 4*((m:ℝ)-n)*3^101)
    (ht : explore exc r i z x a y b p q = true) : exc (n%2^h) = true := by
  induction r generalizing i z x a y b p q t with
  | zero =>
    have hi : i=h := by omega
    subst i
    have ha := proper pn.slope (ng h le_rfl)
    have hb := proper pm.slope (mg h le_rfl)
    have hf : banned h x a y b = false := by
      simp [banned,not_lt_of_ge ha,not_lt_of_ge hb,
        Bool.eq_false_iff.mpr (secure_veto hs le_rfl pn),
        Bool.eq_false_iff.mpr (secure_veto hs' le_rfl pm)]
    simp only [explore,hf,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq] at ht
    rcases ht with hl|hl
    · have pa := pn.count
      have pb := pm.count
      have le : (p:ℝ) ≤ q+(coin h a:ℝ)+3*(coin h b:ℝ) := by exact_mod_cast hl
      rw [hp,hq,exact_coin pn.slope (by omega),exact_coin pm.slope (by omega)] at le
      have hcut := LateArrivalBarrier.at101 hn hh hu (t:=h) (by omega) hm he hw
      rw [show 3/gain h m=3*(1/gain h m) by ring] at hcut
      exfalso
      linarith only [le,mul_lt_mul_of_pos_right hcut (by positivity : (0:ℝ)<3^101)]
    · rwa [nz,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hz]
  | succ r ih =>
    have hi : i ≤ h := by omega
    have ha := proper pn.slope (ng i hi)
    have hb := proper pm.slope (mg i hi)
    have hf : banned i x a y b = false := by
      simp [banned,not_lt_of_ge ha,not_lt_of_ge hb,
        Bool.eq_false_iff.mpr (secure_veto hs hi pn),
        Bool.eq_false_iff.mpr (secure_veto hs' hi pm)]
    have pa := pn.count
    have pb := pm.count
    have a' : ((p+coin i a:ℕ):ℝ) = weight (i+1) n * 3^101 := by
      rw [Nat.cast_add,hp,exact_coin pn.slope (by omega),
        show weight (i+1) n = weight i n+1/gain i n from sum_range_succ _ _,add_mul]
    have b' : ((q+coin i b:ℕ):ℝ) = weight (i+1) m * 3^101+4*((m:ℝ)-n)*3^101 := by
      rw [Nat.cast_add,hq,exact_coin pm.slope (by omega),
        show weight (i+1) m = weight i m+1/gain i m from sum_range_succ _ _]
      ring
    simp only [explore,hf,Bool.false_or,decide_eq_true_eq] at ht
    split at ht
    · rename_i hl
      have le : ((p+coin i a:ℕ):ℝ)+bank (i+1) r ≤ q+3*(coin i b:ℝ) := by exact_mod_cast hl
      rw [a',hq,exact_coin pm.slope (by omega)] at le
      have hcut := LateArrivalBarrier.at101 hn hh hu (t:=i) (by omega) hm he hw
      rw [show 3/gain i m=3*(1/gain i m) by ring] at hcut
      have hmax := cover (n:=n) (show i+1+r≤101 by omega) (fun k hk => ng k (by omega))
      rw [show i+1+r=h by omega] at hmax
      have hn0 : 0 < 1/gain h n := one_div_pos.mpr (gain_pos _ _)
      exfalso
      linarith only [le,hmax,mul_lt_mul_of_pos_right hcut (by positivity : (0:ℝ)<3^101),
        mul_pos hn0 (by positivity : (0:ℝ)<3^101)]
    · have l := advance pn
      have v := advance pm
      have hc := Bool.and_eq_true_iff.mp ht
      have hlt := Nat.mod_add_div t 2
      rcases (show t%2=0 ∨ t%2=1 by omega) with u|u
      · simp only [u,Nat.mul_zero,Nat.zero_add,Nat.add_zero] at l v hlt
        have eq : n=z+2^(i+1)*(t/2) := by rw [nz,pow_succ,mul_assoc, hlt]
        exact ih (by omega) (by rw [pow_succ]; omega) eq l v a' b' hc.1
      · simp only [u,Nat.mul_one] at l v hlt
        have eq : n=z+2^i+2^(i+1)*(t/2) := by
          rw [nz,pow_succ]
          calc
            _ = z+2^i*(1+2*(t/2)) := by rw [hlt]
            _ = _ := by ring
        exact ih (by omega) (by rw [pow_succ]; omega) eq l v a' b' hc.2

theorem exceptions {n h m j : ℕ} {exc : ℕ → Bool} (hn : 2^20 ≤ n) (hh : 2 ≤ h)
    (hu : h ≤ 101) (hm : n < m) (he : shortcutStep^[h] n = shortcutStep^[j] m)
    (hw : Wins m j) (check : ∀ d, Neighbor n (n+d) → checked exc d h = true) :
    exc (n%2^h) = true := by
  rcases classify hn hh hu he hw with a|a|⟨hne,hj,_,ng,mg,_⟩
  · omega
  · omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm.le
  have l : Path n 0 0 0 n := by constructor <;> simp [shortcutSlope]
  have v : Path (n+d) 0 d 0 n := by constructor <;> simp [shortcutSlope,add_comm]
  exact sound n (n+d) h j exc hn hh hu hm he hw (safe hn hu hm.le he hw)
    (protected_path hw (by omega)) ng (fun i hi => mg i (by omega))
    (i:=0) (r:=h) (z:=0) (by omega) (by decide) (by simp) l v
    (p:=0) (q:=4*d*3^101) (by simp [weight]) (by simp [weight] <;> ring_nf <;> simp) (check d hne)

theorem combine {n h : ℕ} {exc : ℕ → Bool} (hn : 2^20 ≤ n) (hh : 2 ≤ h) (hu : h ≤ 101)
    (hnx : exc (n%2^h) ≠ true)
    (hc : ∀ d, Neighbor n (n+d) → checked exc d h = true) :
    Wins n h ↔ SmallerTest n h := by
  apply OptimalEndpoint.reduce (by omega)
  intro m j he hw
  rcases classify hn hh hu he hw with a|a|a
  · exact Or.inl a
  · exact Or.inr a
  have hm : n < m := by have := a.1; unfold Neighbor at this; omega
  exact (hnx (exceptions hn hh hu hm he hw hc)).elim

theorem endpoint67 {n : ℕ} (hn : 2^20≤n) (hr : n%9 ≠ 3 ∧ n%9 ≠ 6) :
    Wins n 67 ↔ SmallerTest n 67 := by
  apply combine (exc:=fun _ => false) hn (by decide) (by decide) (by decide)
  intro d hd
  unfold Neighbor at hd
  rcases (show d=8 ∨ d=12 by omega) with rfl|rfl <;> decide +kernel

#print axioms exceptions
#print axioms endpoint67
end
end CollatzConjecture.RivalResidues

import Collatz.Community.Ledger.ActualTrueTroughBridge

/-!
# Sound modular certificates for universal two-rise bounds

The Run and modular-inverse argument extend the original ThreeRiseSoundness
proofs without changing that author's source or credit. The original two-rise
residue handoff on this task is due to Joshua Alsalihi. The 206/247 table rows
and Paper206Prefix consumer retain their original discovery/formalization
credit. This file proves a finite certificate's soundness for arbitrary
integer runs and then for actual cycle heights; no table premise is assumed.
-/
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option exponentiation.threshold 25000
namespace CollatzConjecture.TwoRiseCertificate
open Finset HeavyCyclic HercherFloor HercherThreeRise ThreeRiseArithmetic ActualTrueTrough

def bits (B a e : ℕ) : ℕ := e + max 1 (B+1-a)

def inverse (k : ℕ) : ℕ := (2^(k+(if k%2=0 then 1 else 0))+1)/3

def residue (B a e : ℕ) : ℕ :=
  let k := bits B a e
  let m := 2^k
  ((m+1-2^e)*Nat.powMod (inverse k) a m)%m

/-- The inverse identity is checked along with the residue exclusion;
the soundness proof does not trust the inverse-generating algorithm. -/
def checkCase (N B a e : ℕ) : Bool :=
  let k := bits B a e
  decide ((3*inverse k)%2^k=1) && decide (2^(N-a)<residue B a e)

def checkBand (N B lo len : ℕ) : Bool :=
  (List.range' lo len).all fun a =>
    (List.range' 1 (2*N)).all fun e => checkCase N B a e

def checkRow (N B : ℕ) : Bool := checkBand N B 1 N

theorem case_spec {N B a e : ℕ} (hc : checkCase N B a e = true) :
    (3*inverse (bits B a e))%2^(bits B a e)=1 ∧
      2^(N-a)<residue B a e := by
  simpa only [checkCase,Bool.and_eq_true,decide_eq_true_eq] using hc

theorem residue_spec {B a e : ℕ} (_ha : 1 ≤ a) (he : 1 ≤ e)
    (hinv : (3*inverse (bits B a e))%2^(bits B a e)=1) :
    Nat.ModEq (2^(bits B a e)) (3^a*residue B a e)
      (2^(bits B a e)+1-2^e) := by
  let k := bits B a e
  let m := 2^k
  let v := inverse k
  have hmp : 1 < m := by
    have hk : 1 ≤ k := by dsimp [k,bits];omega
    have hh : (2:ℕ) ≤ 2^k := by simpa using pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) hk
    dsimp [m];omega
  have hbase : Nat.ModEq m (3*v) 1 := by
    change (3*v)%m=1%m
    simpa only [Nat.mod_eq_of_lt hmp] using hinv
  have hr : Nat.ModEq m (residue B a e) ((m+1-2^e)*v^a) := by
    change (((m+1-2^e)*Nat.powMod v a m)%m)%m=_
    simp [Nat.powMod_def,Nat.mul_mod]
  have hp := (hbase.pow a).mul_left (m+1-2^e)
  have hp' : Nat.ModEq m (3^a*((m+1-2^e)*v^a)) (m+1-2^e) := by
    simpa only [mul_pow,one_pow,mul_one,one_mul,mul_assoc,mul_left_comm,mul_comm] using hp
  exact (hr.mul_left (3^a)).trans hp'

theorem violating_pair_residue {B a e b f x y z : ℕ}
    (r₁ : Run a e x y) (r₂ : Run b f y z)
    (hinv : (3*inverse (bits B a e))%2^(bits B a e)=1)
    (hbad : B < a+b) :
    ∃ t, 0<t ∧ x+1=2^a*t ∧ t%2^(bits B a e)=residue B a e := by
  obtain ⟨t,ht,hto,hx,hy⟩ := run_quotient r₁
  obtain ⟨u,hu,huo,hy₂,hz⟩ := run_quotient r₂
  let h := max 1 (B+1-a)
  let m := 2^(e+h)
  let c := m+1-2^e
  have hh : h ≤ b := by dsimp [h];have := r₂.apos;omega
  obtain ⟨v,hv⟩ := dvd_trans (pow_dvd_pow 2 hh) (show 2^b ∣ y+1 from ⟨u,hy₂⟩)
  have heq : 3^a*t+2^e=m*v+1 := by
    dsimp [m]
    rw [pow_add]
    calc
      3^a*t+2^e = 2^e*(y+1)+1 := by nlinarith [hy]
      _ = 2^e*(2^h*v)+1 := by rw [hv]
      _ = _ := by ring
  have hce : c+2^e=m+1 := by
    have hl : (2:ℕ)^e ≤ m := by dsimp [m];gcongr;omega
    dsimp [c];omega
  have hmpos : 0 < m := by dsimp [m];positivity
  have htmod : Nat.ModEq m (3^a*t+2^e) 1 := by rw [heq];simp [Nat.ModEq]
  have hcmod : Nat.ModEq m (c+2^e) 1 := by rw [hce];simp [Nat.ModEq]
  have htc := Nat.ModEq.add_right_cancel' (2^e) (htmod.trans hcmod.symm)
  have hrc : Nat.ModEq m (3^a*residue B a e) c :=
    residue_spec r₁.apos r₁.epos hinv
  have hcop : m.gcd (3^a)=1 := (by decide : Nat.Coprime 2 3).pow (e+h) a
  have htr := Nat.ModEq.cancel_left_of_coprime hcop (htc.trans hrc.symm)
  have hrlt : residue B a e < m := by unfold residue;exact Nat.mod_lt _ hmpos
  have htres : t%m=residue B a e := by
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt hrlt] using htr
  exact ⟨t,ht,hx,htres⟩

/-- One finite row check bounds every compatible pair of actual positive
integer Runs starting at x+1<=2^N. No exception list or coverage assumption. -/
theorem sound {N B a e b f x y z : ℕ} (hN : 0<N)
    (hc : checkRow N B=true) (r₁ : Run a e x y) (r₂ : Run b f y z)
    (hx : x+1 ≤ 2^N) : a+b ≤ B := by
  have ha := run_source_bound r₁ hx
  have he : e < 2*N := run_fall_bound r₁ hx
    (by simpa only [pow_mul,Nat.reducePow] using Nat.pow_lt_pow_left (by decide : (3:ℕ)<4) (by omega : N≠0))
  have hcase : checkCase N B a e=true := by
    unfold checkRow checkBand at hc
    rw [List.all_eq_true] at hc
    have ha' : a ∈ List.range' 1 N := by simp only [List.mem_range'_1];have := r₁.apos;omega
    have hh := hc a ha'
    rw [List.all_eq_true] at hh
    exact hh e (by simp only [List.mem_range'_1];have := r₁.epos;omega)
  obtain ⟨hinv,hres⟩ := case_spec hcase
  by_contra! hbad
  obtain ⟨t,ht,hxt,htres⟩ := violating_pair_residue r₁ r₂ hinv hbad
  have htmax : t ≤ 2^(N-a) := by
    have heq : 2^N=2^a*2^(N-a) := by rw [←pow_add];congr 1;omega
    rw [hxt,heq] at hx
    exact Nat.le_of_mul_le_mul_left hx (by positivity)
  have hle : residue B a e ≤ t := htres ▸ Nat.mod_le t _
  omega

theorem of_height {N B : ℕ} (hN : 0<N) (hc : checkRow N B=true)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (s : Fin (heavy w).card) (j : ℕ) (hh : height w s j ≤ N) :
    rise w s j + rise w s (j+1) ≤ B := by
  have hx : endpoint w (phase w s j)+1 ≤ 2^N := by
    have hp : 0 < ((endpoint w (phase w s j):ℝ)+1) := by positivity
    have hlog : Real.logb 2 ((endpoint w (phase w s j):ℝ)+1) ≤ Real.logb 2 ((2:ℝ)^N) := by
      change Real.logb 2 ((endpoint w (phase w s j):ℝ)+1) ≤ (N:ℝ) at hh
      rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one]
      exact hh
    have he := (Real.logb_le_logb (by norm_num : (1:ℝ)<2) hp (by positivity)).mp hlog
    exact_mod_cast he
  have r₁ := actual_run w ha hd hi (phase w s j)
  have r₂ := actual_run w ha hd hi (phase w s (j+1))
  rw [←at_succ] at r₁
  exact sound hN hc r₁ r₂ hx

#print axioms sound
#print axioms of_height
end CollatzConjecture.TwoRiseCertificate

import Collatz.Community.Ledger.WalletSecondReleasePurchase

namespace CollatzConjecture.WalletTertiaryReverse
open WalletWholeCalledExit (Y B O)
open WalletMatchedCycles (follow)
open WalletMatchedReturn (periodic)
open WalletScaledSignedLift (physical)
local notation "T" => shortcutStep

def N (k t : ℕ) := 2^k*((t+1)/3^k)-1

theorem address {m v l k t : ℕ} (cut : 2^l*t+1=3^m*v) (enough : k ≤ m)
    (phase : 3^k ∣ 2^l-1) : 3^k∣t+1 :=by
  have pos : 0<2^l :=by positivity
  have split : 2^l*(t+1)=3^m*v+(2^l-1) :=by rw [←cut,Nat.mul_add,Nat.mul_one];omega
  have div : 3^k ∣ 3^m*v :=dvd_mul_of_dvd_left (pow_dvd_pow _ enough) _
  have cp:Nat.Coprime (3^k) (2^l):=(show Nat.Coprime 3 2 by decide).pow k l
  exact cp.dvd_of_dvd_mul_left (by rw [split];exact dvd_add div phase)

theorem reverse {k t : ℕ} (div : 3^k∣t+1) :
    T^[k] (N k t)=t :=by
  obtain ⟨w,h⟩:=div
  have wpos:0<w:=by by_contra! q;simp [Nat.eq_zero_of_le_zero q] at h
  have eq:N k t+1=2^k*w :=by
    unfold N;rw [h,Nat.mul_div_cancel_left _ (by positivity)]
    exact Nat.sub_add_cancel (show 0<2^k*w by positivity)
  have start:(1:ℤ)*(N k t)= -1+2^k*(w:ℤ) :=by
    have e:(N k t:ℤ)+1=2^k*(w:ℤ):=by exact_mod_cast eq
    linarith only [e]
  have tr:=physical (n:=N k t) (q:=1) (j:=k) (x:=-1) (u:=(w:ℤ)) (by decide) start
  have ret:=periodic (by decide +kernel : follow 1 0 (-1)=(-1,0)) (by decide +kernel : follow 1 1 (-1)=(-1,1)) k
  simp only [zero_add,one_mul] at ret
  norm_num only [Nat.cast_one] at tr;rw [ret] at tr
  change (1:ℤ)*(T^[k] (N k t):ℤ)= -1+3^k*(w:ℤ) at tr
  have ed:(t:ℤ)+1=3^k*(w:ℤ):=by exact_mod_cast h
  exact Int.ofNat_inj.mp (by linarith only [tr,ed])

theorem fee {k t cap : ℕ} (div : 3^k∣t+1) :
    N k t≤cap ↔ 2^k*(t+1)≤3^k*(cap+1) :=by
  obtain ⟨w,eq⟩:=div
  unfold N
  rw [eq,Nat.mul_div_cancel_left _ (by positivity),show 2^k*(3^k*w)=3^k*(2^k*w) by ac_rfl]
  constructor
  · intro h;exact Nat.mul_le_mul_left _ (by omega)
  · intro h;have u:=Nat.le_of_mul_le_mul_left h (show 0<3^k by positivity);omega

theorem positive {k t : ℕ} (kpos : 0<k) (div : 3^k∣t+1) : 0<N k t :=by
  obtain ⟨w,eq⟩:=div
  have wp:0<w:=by by_contra! z;simp [Nat.eq_zero_of_le_zero z] at eq
  have big:2≤2^k:=Nat.pow_le_pow_right (n:=2) (by decide) kpos
  have lower:2≤2^k*w:=big.trans (Nat.le_mul_of_pos_right _ wp)
  unfold N;rw [eq,Nat.mul_div_cancel_left _ (by positivity)];omega

theorem target {j l v t : ℕ} (base : T^[j] (Y v)=2^l*t) : T^[l+j] (Y v)=t :=by
  have h:=physical (q:=1) (j:=l) (n:=T^[j] (Y v)) (x:=0) (u:=(t:ℤ)) (by decide)
    (by rw [base];push_cast;ring)
  have r:=periodic (by decide +kernel : follow 1 0 0=(0,0)) (by decide +kernel : follow 1 1 0=(0,0)) l
  simp only [zero_add,one_mul,zero_mul] at r
  norm_num only [Nat.cast_one] at h; rw [r] at h
  rw [Function.iterate_add_apply];apply Int.ofNat_inj.mp
  simpa only [one_mul,pow_zero,zero_add] using h

theorem funded {j l v t m w k : ℕ} (below : ∀ n,0<n → n≤2*B v → ReachesOne n)
    (base : T^[j] (Y v)=2^l*t) (cut : 2^l*t+1=3^m*w)
    (pos : 0<k) (enough : k ≤ m) (phase : 3^k∣2^l-1)
    (budget : 2^k*(t+1)≤3^k*(2*B v+1)) :
    ReachesOne (O v) ∧ ReachesOne (9*O v-1) ∧ ReachesOne (9*B v-1) :=by
  have d:=address cut enough phase
  exact WalletSecondReleasePurchase.reaches_of_native below (positive pos d) ((fee d).mpr budget)
    ((target base).trans (reverse d).symm)

#print axioms address
#print axioms reverse
#print axioms fee
#print axioms funded
end CollatzConjecture.WalletTertiaryReverse

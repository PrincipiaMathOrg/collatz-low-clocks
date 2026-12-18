import Collatz.Community.Ledger.TriplingClockThreeDepthSixReduction

/-! # Deep upper-selected clock-three (1,3) face-price slice

Lemmas `faceRank` … `lower_ray_funded` are @williamblount's draft from n-652ab85510 (scratch
f1e1b2e044de4054b129db651c184670), with the `rank` unfoldings routed through the landed
`rank_free`/`rank_charged`, the hypothesis `split` renamed (it is a tactic keyword) and the
32-step ray rewritten through `shortcutIterate_add_pow`. `slice` assembles them: for
27u = 1+8v, v+1 = 2^(e+1) m with e ≥ 28 and 3^e m ≡ 1 mod 4, original Below at the face-128
rank V gives P u ↔ P v. -/

namespace CollatzConjecture.TriplingFace128DeepSlice

open Function
open TriplingAffineRoute
open TriplingClockThreeDepthSixTree (banned)
open private iter_label fork_core from Collatz.Community.Ledger.TriplingTowerForkRoute

def faceRank (n : ℕ) : ℕ :=
  if 128 ∣ n then n else TriplingChargedClassRank.rank banned n

theorem faceRank_floor (n : ℕ) : n ≤ faceRank n := by
  unfold faceRank
  split
  · exact le_rfl
  · by_cases h : TriplingChargedClassRank.Free banned n
    · rw [TriplingChargedClassRank.rank_free h]
    · rw [TriplingChargedClassRank.rank_charged h]; omega

theorem faceRank_le (n : ℕ) :
    faceRank n ≤ TriplingChargedClassRank.rank banned n := by
  unfold faceRank
  split
  · by_cases h : TriplingChargedClassRank.Free banned n
    · rw [TriplingChargedClassRank.rank_free h]
    · rw [TriplingChargedClassRank.rank_charged h]; omega
  · exact le_rfl

theorem prices : TriplingChargedClassRank.Prices banned faceRank := by
  intro x k permitted
  exact (faceRank_le _).trans (TriplingChargedClassRank.prices banned x k permitted)

theorem interval {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B n : ℕ} (below : TriplingAgreementBelowWith faceRank P B)
    (pos : 0 < n) (fee : 38*n < faceRank B) : P n ↔ P 1 :=
  TriplingClockThreeDepthSixTree.interval hp prices below pos fee

theorem retain_off128 {P : ℕ → Prop} {B : ℕ} (off : ¬ 128 ∣ B)
    (below : TriplingAgreementBelowWith faceRank P B) :
    TriplingAgreementBelowWith (TriplingChargedClassRank.rank banned) P B := by
  intro c pos adm small
  apply below c pos adm
  exact (faceRank_le c).trans_lt (by simpa [faceRank,off] using small)

theorem quarter_gate_five {u v c : ℕ}
    (shape : 27*u=1+8*v) (quarter : v+1=4*c) : c%9=5 := by omega

theorem half_gate_one {u v c : ℕ}
    (shape : 27*u=1+8*v) (half : v+1=2*c) : c%9=1 := by omega

theorem half_fee_iff {u v c F : ℕ} (u2 : 2≤u) (Fpos : 0<F)
    (shape : 27*u=1+8*v) (half : v+1=2*c) :
    F*c<2*u ↔ F=1 := by
  have hc : c<2*u := by omega
  have high : 2*u≤2*c := by omega
  constructor
  · intro h
    by_contra hF
    exact (not_lt_of_ge (high.trans (Nat.mul_le_mul_right c (show 2≤F by omega)))) h
  · rintro rfl
    simpa using hc

theorem right_fork_funded {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {u v : ℕ} (u2 : 2≤u) (shape : 27*u=1+8*v) (deep : 256 ∣ v+1)
    (below : TriplingAgreementBelowWith faceRank P (2*u)) : P (2*v+1) ↔ P 1 := by
  obtain ⟨k,hk⟩ := deep
  let c := 128*k
  have half : v+1=2*c := by dsimp [c]; omega
  have cp : 0<c := by omega
  have div : 128 ∣ c := ⟨k,rfl⟩
  have bc : c<2*u := by omega
  have price : faceRank c < faceRank (2*u) := by
    rw [show faceRank c=c by simp [faceRank,div]]
    exact bc.trans_le (faceRank_floor (2*u))
  have bought := below c cp (half_gate_one shape half) price
  have start : 2*v+1=2^2*c-1 := by omega
  have right : P (2*v+1) ↔ P (9*c-1) := by
    rw [start]
    exact iter_label hp (adaptive_odd_shift 2 c cp)
  have left : P c ↔ P k := iter_label hp (shortcutFork_halvings 7 k)
  have kp : 0<k := by dsimp [c] at cp; omega
  have room : 38*k<2*u := by dsimp [c] at bc; omega
  have funded := interval hp below kp (room.trans_le (faceRank_floor (2*u)))
  exact right.trans (bought.symm.trans (left.trans funded))

theorem upper_selected {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {e m v : ℕ} (pos : 0 < m) (hsplit : v+1=2^(e+1)*m)
    (pick : (3^e*m)%4=1) : P v ↔ P (2*v+1) := by
  let q := 3^e*m
  have p4 : q%4=1 := pick
  have l1 := iter_label hp (adaptive_odd_shift (e+1) m pos)
  have l2 := iter_label hp (adaptive_odd_shift (e+2) m pos)
  rw [←hsplit, show (3:ℕ)^(e+1)*m=3*q by dsimp [q]; rw [pow_succ]; ring,
    show v+1-1=v by omega] at l1
  have hx : 2^(e+2)*m-1=2*v+1 := by
    rw [show 2^(e+2)*m=2*(2^(e+1)*m) by rw [show e+2=(e+1)+1 by omega,pow_succ]; ring,
      ←hsplit]
    omega
  rw [hx, show (3:ℕ)^(e+2)*m=9*q by dsimp [q]; rw [pow_add]; ring] at l2
  have h := fork_core hp (3*q/4)
  rw [show 4*(3*q/4)+2=3*q-1 by omega,show 12*(3*q/4)+8=9*q-1 by omega] at h
  exact l1.trans (h.trans l2.symm)

set_option maxHeartbeats 2000000 in
theorem lower_ray_funded {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (below : TriplingAgreementBelowWith faceRank P
      (2*(636291451+4294967296*k))) : P (636291451+4294967296*k) ↔ P 1 := by
  have run : shortcutStep^[32] (636291451+4294967296*k)=19131877+129140163*k := by
    have h := shortcutIterate_add_pow 32 636291451 k
    have b : shortcutStep^[32] 636291451=19131877 := by decide +kernel
    have sl : shortcutSlope 32 636291451=129140163 := by decide +kernel
    rw [b, sl] at h
    rw [show (4294967296:ℕ)*k = 2^32*k by norm_num]
    exact h
  have tiny : 38*(19131877+129140163*k)<2*(636291451+4294967296*k) := by omega
  have pos : 0 < 19131877+129140163*k := by omega
  have fee : 38*(19131877+129140163*k) < faceRank (2*(636291451+4294967296*k)) :=
    tiny.trans_le (faceRank_floor _)
  exact (iter_label hp run).trans (interval hp below pos fee)

set_option maxHeartbeats 2000000 in
-- The whole deep upper-selected slice of the (3;1,3) callback at the face-128 rank.
theorem slice {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {u v e m : ℕ} (shape : 27*u=1+8*v) (pos : 0 < m) (hsplit : v+1=2^(e+1)*m)
    (deep : 28 ≤ e) (pick : (3^e*m)%4=1)
    (below : TriplingAgreementBelowWith faceRank P (2*u)) : P u ↔ P v := by
  have h29 : 2^29 ∣ v+1 := by
    rw [hsplit]; exact Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 (by omega)) m
  obtain ⟨t, ht⟩ := h29
  norm_num at ht
  have hu : u = 636291451 + 4294967296*(u/4294967296) := by omega
  have d256 : 256 ∣ v+1 := ⟨2097152*t, by omega⟩
  have u2 : 2 ≤ u := by omega
  have up := upper_selected hp pos hsplit pick
  have rf := right_fork_funded hp u2 shape d256 below
  have lr := lower_ray_funded hp (u/4294967296) (by rw [← hu]; exact below)
  rw [← hu] at lr
  exact lr.trans (rf.symm.trans up.symm)

#print axioms interval
#print axioms retain_off128
#print axioms right_fork_funded
#print axioms upper_selected
#print axioms lower_ray_funded
#print axioms slice
end CollatzConjecture.TriplingFace128DeepSlice

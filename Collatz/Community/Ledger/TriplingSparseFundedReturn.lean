import Collatz.Community.Ledger.TriplingSparseUpperReceiver
import Collatz.Community.Ledger.TriplingOneFamilyOriginalBelowInterval
import Mathlib.Data.Nat.ModEq

namespace CollatzConjecture.TriplingSparseFundedReturn
open Function
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private abbrev fundedCenter : ℕ := 6301525313350712286358789026514226138

theorem lower_funded (B t : ℕ) (shape : 27*B+2=16*t) (tower : 2^119 ∣ t) :
    67240278*shortcutStep^[123] B < B := by
  obtain ⟨z,hz⟩ := tower
  have rem : Nat.ModEq (2^123) (27*B) (27*fundedCenter) := by
    apply Nat.ModEq.add_right_cancel' 2
    have d : 2^123 ∣ 27*B+2 := ⟨z,by rw [shape,hz,←mul_assoc]; rfl⟩
    exact d.modEq_zero_nat.trans (by decide : Nat.ModEq (2^123) 0 (27*fundedCenter+2))
  have h := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd (2^123) 27=1) rem
  change B%2^123=fundedCenter%2^123 at h
  have ch : fundedCenter%2^123=fundedCenter := by decide
  rw [ch] at h
  let k := B/2^123
  have form : B=fundedCenter+2^123*k := by
    exact (Nat.mod_add_div B (2^123)).symm.trans (congrArg (fun x : ℕ => x+2^123*k) h)
  rw [form,shortcutIterate_add_pow]
  have a : shortcutStep^[123] fundedCenter=75362059155939917358745659025 := by decide +kernel
  have b : shortcutSlope 123 fundedCenter=3^61 := by decide +kernel
  rw [a,b,mul_add,←mul_assoc]; exact Nat.add_lt_add_of_lt_of_le (by decide) (Nat.mul_le_mul_right k (by decide))

open TriplingSparseWitness TriplingSparseObstruction TriplingSparseUpperReceiver
private theorem reserve (g : ℕ) :
    let N := 2*(g+24)
    2^N * 2^(g+24) ≤ 3^N := by
  have le := Nat.pow_le_pow_left (show 2^3 ≤ (3:ℕ)^2 by decide) (g+24)
  rw [←pow_mul,←pow_mul] at le
  dsimp only; rw [←pow_add]; convert le using 2 <;> omega

private theorem upper_at (k : ℕ) :
    shortcutStep^[3] (9*(10+144*k)-1)=6*(17+243*k)-1 := by
  have e := shortcutIterate_add_pow 3 89 (162*k)
  rw [show 9*(10+144*k)-1=89+2^3*(162*k) by omega,e,
    show shortcutStep^[3] 89=101 by decide,show shortcutSlope 3 89=9 by decide]; omega

private theorem certificate (k : ℕ) (hk : 1 ≤ k)
    (surv : ∀ i ≤ (39+576*k).size, 39+576*k ≤ shortcutStep^[i] (39+576*k)) :
    oorWitness (10+144*k) := by
  refine ⟨k-1,by omega,?_,?_⟩
  · have e := shortcutIterate_add_pow 2 39 (144*k)
    rw [show 615+576*(k-1)=39+2^2*(144*k) by omega,e,
      show shortcutStep^[2] 39=89 by decide,show shortcutSlope 2 39=9 by decide]; omega
  · rwa [show 615+576*(k-1)=39+576*k by omega]

private theorem upper_funded (g N Z Y w z r k B : ℕ) (nform : N=2*(g+24))
    (base : shortcutStep^[g] z=101) (zform : Z=z+2^(g+1)*r) (rk : r ≤ k)
    (kb : 5 ≤ k) (bb : B=10+144*k) (fz : Z+1=3^N*w) (fy : Y+1=2^N*w) :
    67240278*Y < B := by
  have init := half_bound g z
  rw [base] at init
  have gp : 0 < 2^g := by positivity
  have max : Z+1 ≤ 2^g*(102+2*r) := by
    rw [zform,pow_succ,mul_add,mul_assoc]
    omega
  have credit := Nat.mul_le_mul_right w (reserve g)
  change 2^(2*(g+24))*2^(g+24)*w ≤ 3^(2*(g+24))*w at credit
  rw [←nform,mul_comm (2^N) _,mul_assoc,←fy,←fz,pow_add] at credit
  have scaled : 2^g*(2^24*(Y+1)) ≤ 2^g*(102+2*r) := by rw [←mul_assoc]; exact credit.trans max
  have small := Nat.le_of_mul_le_mul_left scaled gp
  omega

theorem funded_receiver (H : ℕ) :
    ∃ r k t L B Y D : ℕ, k=3^H*r ∧ t=17+243*k ∧ B=10+144*k ∧
      4*H+100 ≤ L ∧ 2^L ∣ t ∧ oorWitness B ∧
      0 < Y ∧ D ≤ 18*H+156 ∧ 67240278*Y < B ∧
      shortcutStep^[D] Y=shortcutStep^[3] (9*B-1) ∧ 67240278*shortcutStep^[123] B < B := by
  obtain ⟨g,z,cap,zp,F⟩ := inverse_prefix (H+6) 101 (by decide) (by decide)
  let N := 2*(g+24)
  let L := 4*(H+N)+100
  obtain ⟨r,div,lo,hi,cong⟩ := choose_parameter H g z N
  let k := 3^H*r
  let t := 17+3^(H+5)*r
  let B := 10+144*k
  change 2^L ∣ t at div
  change 2^L ≤ t at lo
  have ht : t=17+243*k := by dsimp [t,k]; rw [pow_add]; ring
  have p : 2^10 ≤ (2:ℕ)^L := Nat.pow_le_pow_right (by decide) (by clear * - L; dsimp [L]; omega)
  have hk : 1 ≤ k := by clear * - ht lo p; omega
  have shape : 27*B+2=16*t := by clear * - ht; dsimp [B]; omega
  have div119 : 2^119 ∣ t := dvd_trans (pow_dvd_pow _ (show 119 ≤ L by clear * - L; dsimp [L,N]; omega)) div
  have early : shortcutStep^[3] (9*B-1)=6*t-1 := ht.symm ▸ upper_at k
  let Z := z+2^(g+1)*r
  have eq : shortcutStep^[g] Z=6*t-1 := by
    change shortcutStep^[g] (z+2^(g+1)*r)=_
    rw [pow_succ,mul_assoc,F]
    have s : 3^(H+6)*(2*r)=6*(3^(H+5)*r) := by
      rw [show H+6=(H+5)+1 by rfl,pow_succ]; ring
    rw [s]; clear * - t; dsimp [t]; omega
  obtain ⟨w,hw⟩ := cong
  change z+1+2^(g+1)*r=3^N*w at hw
  have f : Z+1=3^N*w := by clear * - hw Z; dsimp [Z]; omega
  have wp : 0 < w := by
    clear * - f
    by_contra! h; rw [show w=0 by omega,mul_zero] at f; omega
  let Y := 2^N*w-1
  have yPos : 0 < Y := by
    have le : 2^1 ≤ (2:ℕ)^N := Nat.pow_le_pow_right (by decide) (by dsimp [N]; omega)
    have cmp : 2^N*1 ≤ 2^N*w := Nat.mul_le_mul_left _ wp
    clear * - cmp le Y; dsimp [Y]; omega
  have ySize : Y+1=2^N*w := Nat.sub_add_cancel (by positivity : 0 < 2^N*w)
  have towerY : shortcutStep^[N] Y=Z := by
    change shortcutStep^[N] (2^N*w-1)=_
    rw [tower _ _ wp,←f]; omega
  have run0 : shortcutStep^[g] z=101 := by simpa using F 0
  have rk : r ≤ k := by simpa using Nat.mul_le_mul_right r (show 0 < 3^H by positivity)
  have kb : 5 ≤ k := by clear * - ht lo p; omega
  have price := upper_funded g N Z Y w z r k B rfl run0 rfl rk kb rfl f ySize
  have member := certificate k hk (survives (H+N) k t ht div hi)
  exact ⟨r,k,t,L,B,Y,g+N,rfl,ht,rfl,by clear * - L; dsimp [L]; omega,div,member,yPos,by clear * - cap N; dsimp [N]; omega,
    price,by rw [iterate_add_apply,towerY,eq,early],lower_funded B t shape div119⟩



private theorem iter_label {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (d x : ℕ) :
    P x ↔ P (shortcutStep^[d] x) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem iter_pos (d x : ℕ) (hx : 0 < x) : 0 < shortcutStep^[d] x := by
  induction d with
  | zero => exact hx
  | succ d ih =>
    rw [iterate_succ_apply',shortcutStep]
    split <;> rename_i h <;> rw [Nat.even_iff] at h <;> omega

theorem compare_at_original_labels {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (B Y D : ℕ) (bp : 0 < B) (yp : 0 < Y) (price : 67240278*Y < B)
    (meet : shortcutStep^[D] Y=shortcutStep^[3] (9*B-1))
    (lower : 67240278*shortcutStep^[123] B < B)
    (low : ∀ x, 0 < x → 67240278*x < B → (P x ↔ P 1)) : P B ↔ P (9*B-1) := by
  have lb := (iter_label hp 123 B).trans (low _ (iter_pos _ _ bp) lower)
  have ub := iter_label hp 3 (9*B-1)
  rw [←meet] at ub
  exact lb.trans ((ub.trans ((iter_label hp D Y).symm.trans (low _ yp price))).symm)


/-- Original-rank comparison at a genuine sparse parent with arbitrary clock obstruction horizon. -/
theorem original_sparse_return (H : ℕ) :
    ∃ r k t L B Y D : ℕ, k=3^H*r ∧ t=17+243*k ∧ B=10+144*k ∧
      4*H+100 ≤ L ∧ 2^L ∣ t ∧ oorWitness B ∧ 0 < Y ∧ D ≤ 18*H+156 ∧
      67240278*Y < B ∧ shortcutStep^[D] Y=shortcutStep^[3] (9*B-1) ∧
      67240278*shortcutStep^[123] B < B ∧
      ∀ (P : ℕ → Prop) (V : ℕ → ℕ), (∀ n,P n ↔ P (shortcutStep n)) →
        (∀ c,V c ≤ 1769481*c) → B ≤ V B → TriplingAgreementBelowWith V P B →
        (P B ↔ P (9*B-1)) := by
  obtain ⟨r,k,t,L,B,Y,D,hk,ht,hB,hL,div,mem,yp,hD,paid,meet,lower⟩ := funded_receiver H
  refine ⟨r,k,t,L,B,Y,D,hk,ht,hB,hL,div,mem,yp,hD,paid,meet,lower,?_⟩
  intro P V hp cap floor below
  exact compare_at_original_labels hp B Y D (by omega) yp paid meet lower
    (fun x hx cost => TriplingOneFamilyOriginalBelowInterval.one_family_interval hp cap floor below hx cost)

end CollatzConjecture.TriplingSparseFundedReturn

import Collatz.Community.Ledger.TriplingMersenneSupport
import Mathlib.Tactic.Primality.Lucas

namespace CollatzConjecture.Mersenne9013Sources
open TriplingMersenneSupport TriplingOneFamilySparseRequests Function Mathlib.Tactic.Primality

abbrev J (t : ℕ) := 1238169+3188646*t
abbrev X (t : ℕ) : ℕ := 2^(J t+1)

private theorem fastMod (e m r : ℕ) (check : powMod 2 e m=r) : Nat.ModEq m (2^e) r := by
  change 2^e%m=r%m
  rw [←powMod_def,check,←check,powMod_def,Nat.mod_mod]

theorem mod_source (t : ℕ) : Nat.ModEq 497664 (2^(J t)) 880640 := by
  induction t with
  | zero => exact (fastMod _ _ 382976 (by decide +kernel)).trans (by decide)
  | succ t ih =>
    rw [show J (t+1)=J t+3188646 by unfold J; omega,pow_add]
    exact (ih.mul (fastMod _ _ 483328 (by decide +kernel))).trans (by decide)

theorem mod_X (t : ℕ) : Nat.ModEq (3^14) (X t) 3378688 := by
  induction t with
  | zero => exact fastMod _ _ _ (by decide +kernel)
  | succ t ih =>
    change Nat.ModEq _ (2^(J (t+1)+1)) _
    rw [show J (t+1)+1=(J t+1)+3188646 by unfold J; omega,pow_add]
    exact (ih.mul (fastMod _ _ 1 (by decide +kernel))).trans (by decide)

theorem source_ray (t : ℕ) : ∃ v, 2^(J t)-1=880639+497664*v ∧ X t-1=1761279+995328*v := by
  have res := mod_source t
  change 2^(J t)%497664=880640%497664 at res
  have h := Nat.mod_add_div (2^(J t)) 497664
  have big := Nat.pow_le_pow_right (by decide : 0 < 2) (show 21 ≤ J t by unfold J; omega)
  refine ⟨2^(J t)/497664-1,?_,?_⟩
  · omega
  · unfold X; rw [pow_succ]; omega

theorem X_power (t : ℕ) : ∃ v, X t=2^64*v := by
  refine ⟨2^(J t+1-64),?_⟩
  unfold X; rw [←pow_add]; congr 1; unfold J; omega

theorem X_large (t : ℕ) : 2^64 ≤ X t :=
  Nat.pow_le_pow_right (by decide) (by unfold J; omega)

private theorem possible_mod (m d b v y u : ℕ) (lin : b+d*u=y) (cong : Nat.ModEq m y v) :
    Nat.ModEq (d.gcd m) b v := by
  let g := d.gcd m
  have hd : Nat.ModEq g (d*u) 0 :=
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_left d m) u).modEq_zero_nat
  have eq := hd.add_left b
  rw [Nat.add_zero,lin] at eq
  exact eq.symm.trans (cong.of_dvd (Nat.gcd_dvd_right d m))

theorem ray_residues (r : RequestRay) (t u c : ℕ) (phys : 59049*c+8802998=2^23*X t)
    (par : parent r u=c) :
    let b := 59049*r.parentBase+8802998
    let d := 59049*r.parentStride
    b % d.gcd (2^64)=0 ∧ b % d.gcd (3^14)=(2^23*3378688) % d.gcd (3^14) := by
  have lin : (59049*r.parentBase+8802998)+(59049*r.parentStride)*u=2^23*X t := by
    rw [←phys,←par]; unfold parent; ring
  obtain ⟨v,hv⟩ := X_power t
  have div : 2^64 ∣ 2^23*X t := ⟨2^23*v,by rw [hv]; ac_rfl⟩
  exact ⟨by simpa only [Nat.ModEq,Nat.zero_mod] using possible_mod _ _ _ 0 _ _ lin div.modEq_zero_nat,
    possible_mod _ _ _ _ _ _ lin ((mod_X t).mul_left (2^23))⟩

private def noEarlier (h r : ℕ) :=
  (List.range h).all (fun i => decide (r ≤ shortcutStep^[i] r ∧ 2^i ≤ shortcutSlope i r))

theorem first_at (h r n : ℕ) (res : n%(2^h)=r) (no : noEarlier h r=true)
    (ends : 0 < shortcutStep^[h] r ∧ shortcutStep^[h] r < r ∧ shortcutSlope h r ≤ 2^h) :
    (∀ i < h, n ≤ shortcutStep^[i] n) ∧
      0 < shortcutStep^[h] n ∧ shortcutStep^[h] n < n := by
  let q := n/2^h
  have shape : r+2^h*q=n := by simpa [q,res] using Nat.mod_add_div n (2^h)
  have last : shortcutStep^[h] n=shortcutStep^[h] r + shortcutSlope h r *q := by
    conv_lhs => rw [←shape,shortcutIterate_add_pow]
  refine ⟨?_,by rw [last]; omega,?_⟩
  · intro i hi
    have le := of_decide_eq_true (List.all_eq_true.mp no i (List.mem_range.mpr hi))
    have splitpow : 2^h=(2:ℕ)^i*2^(h-i) := by rw [←pow_add]; congr 1; omega
    have sh : n = r+2^i*(2^(h-i)*q) := by rw [←shape,splitpow]; ring
    conv_rhs => rw [sh,shortcutIterate_add_pow]
    calc n = r+2^i*(2^(h-i)*q) := sh
      _ ≤ _ := Nat.add_le_add le.1 (Nat.mul_le_mul_right _ le.2)
  · rw [last,←shape]
    exact Nat.add_lt_add_of_lt_of_le ends.2.1 (Nat.mul_le_mul_right _ ends.2.2)

private theorem hit_drops (n i x : ℕ) (hit : 0 < shortcutStep^[i] x ∧ shortcutStep^[i] x < n) :
    drops n i x=true := by
  induction i generalizing x with
  | zero => simpa [drops] using hit
  | succ i ih =>
    rw [iterate_succ_apply] at hit
    simp only [drops,Bool.or_eq_true]
    exact Or.inr (ih _ hit)

theorem yields_drop (n h : ℕ) (size : 2^h ≤ n)
    (hit : 0 < shortcutStep^[h] n ∧ shortcutStep^[h] n < n) :
    drops n (Nat.size n) n=true := by
  have hh : h ≤ n.size := by
    by_contra! hlt
    have bad := Nat.size_le.mp hlt.le
    omega
  exact drops_mono _ _ _ _ hh (hit_drops _ _ _ hit)

private theorem source_res (t u n0 s k d h v : ℕ)
    (eq : 3^12*(k+d*u)+587093=2^19*X t)
    (cop : Nat.gcd (2^h) (3^12*d)=1) (len : h ≤ 64)
    (test : (3^12*d*v+(3^12*k+587093))%(2^h)=0) :
    Nat.ModEq (2^h) (n0+s*u) (n0+s*v) := by
  obtain ⟨z,hz⟩ := X_power t
  have div : 2^h ∣ 2^19*X t := by
    rw [hz]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow 2 len) z) _
  have actual : Nat.ModEq (2^h) ((3^12*d)*u+(3^12*k+587093)) 0 := by
    rw [show (3^12*d)*u+(3^12*k+587093)=3^12*(k+d*u)+587093 by ring,eq]
    exact div.modEq_zero_nat
  have exp : Nat.ModEq (2^h) (3^12*d*v+(3^12*k+587093)) 0 := by
    change _ = 0%(2^h); simpa using test
  have cut := Nat.ModEq.add_right_cancel' (3^12*k+587093) (actual.trans exp.symm)
  exact ((Nat.ModEq.cancel_left_of_coprime cop cut).mul_left s).add_left n0

theorem first_A (t u : ℕ) (eq : 3^12*(1+u)+587093=2^19*X t) :
    let n := 615+576*u
    (∀ i < 27, n ≤ shortcutStep^[i] n) ∧
      0 < shortcutStep^[27] n ∧ shortcutStep^[27] n < n := by
  have r := source_res t u 615 576 1 1 27 3333210 (by simpa using eq) (by decide) (by decide) (by decide)
  exact first_at 27 40881383 _ r (by decide +kernel) (by decide +kernel)

theorem first_B (t u : ℕ) (eq : 3^12*(846367+531441*u)+587093=2^19*X t) :
    let n := 28532671+17915904*u
    (∀ i < 26, n ≤ shortcutStep^[i] n) ∧
      0 < shortcutStep^[26] n ∧ shortcutStep^[26] n < n := by
  have r := source_res t u 28532671 17915904 846367 531441 26 24543740 eq (by decide) (by decide) (by decide)
  exact first_at 26 3006399 _ r (by decide +kernel) (by decide +kernel)

theorem first_C (t u : ℕ) (eq : 3^12*(1023514+531441*u)+587093=2^19*X t) :
    let n := 34504639+17915904*u
    (∀ i < 26, n ≤ shortcutStep^[i] n) ∧
      0 < shortcutStep^[26] n ∧ shortcutStep^[26] n < n := by
  have r := source_res t u 34504639 17915904 1023514 531441 26 46913361 eq (by decide) (by decide) (by decide)
  exact first_at 26 3006399 _ r (by decide +kernel) (by decide +kernel)

end CollatzConjecture.Mersenne9013Sources

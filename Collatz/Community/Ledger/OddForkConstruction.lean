import Collatz.Community.Ledger.NegativePrefixLift

/- A family for every positive length of the initial odd run. The
   competing path actually enters through the other edge. No trajectory
   list or computation of residue tables is used. -/
namespace CollatzConjecture.OddForkConstruction
open Function CommonContinuation NegativePrefix BalancedAlternatingDonors
set_option autoImplicit false
set_option maxHeartbeats 1000000

def Contact (n h J : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m < n ∧
    shortcutStep^[J-1] m=2*shortcutStep^[h] n ∧ shortcutStep^[J] m=shortcutStep^[h] n

theorem Contact.smaller {n h J : ℕ} (hc : Contact n h J) : MeetsSmaller n := by
  obtain ⟨m,hm,hlt,_,he⟩ := hc
  by_contra hno
  exact not_le_of_gt hlt (Linked.floor ⟨hm,h,J,he.symm⟩ hno)

/-- An inverse path at -1 supplies a whole progression of positive
    starting values. The extra odd run can have any profitable length. -/
theorem contact {w e u} (p : Path w e u) {n h a : ℕ}
    (hl : w.length=h+e) (he : 0 < e) (hg : 2^(e+a) < 3^a)
    (hd : 2^h ∣ n+1) (hc : 2^e*(n+1) ≡ u-1 [MOD 3^a]) :
    Contact n h (h+e+a) := by
  have hu := bounds p
  have hlb : u ≤ 2^e*(n+1) := hu.2.trans (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' (by omega : u-1 ≤ 2^e*(n+1))).mp hc.symm
  have hvp : 0 < v := by
    by_contra! hv0
    rw [show v=0 by omega,mul_zero] at hv
    omega
  have ha : 0 < a := by
    by_contra! h
    rw [show a=0 by omega,pow_zero] at hg
    have : 1 ≤ 2^(e+0) := Nat.one_le_two_pow
    omega
  have hlow : 2 ≤ 2^a*v :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ a from ha)).trans
      (Nat.le_mul_of_pos_right _ hvp)
  have hhigh : 2^a*v < n+1 := by
    have h1 := Nat.mul_lt_mul_of_pos_right hg hvp
    rw [pow_add,mul_assoc] at h1
    exact Nat.lt_of_mul_lt_mul_left (h1.trans_le (by omega : 3^a*v ≤ 2^e*(n+1)))
  obtain ⟨t,ht⟩ := hd
  have htp : 0 < t := by
    by_contra! hh
    rw [show t=0 by omega,mul_zero] at ht
    omega
  have hz : 3^a*v-1+u=2^w.length*t := by
    rw [hl,add_comm h e,pow_add,mul_assoc,←ht]
    omega
  have ht' : shortcutStep^[h] n=3^h*t-1 := by
    have hh := all_odd_prefix h t htp
    rwa [←ht,Nat.add_sub_cancel] at hh
  have hs : shortcutStep^[h+e+a-1] (2^a*v-1)=2*shortcutStep^[h] n := by
    rw [show h+e+a-1=w.length-1+a by omega,iterate_add_apply,all_odd_prefix a v hvp,ht']
    exact lift_positive p htp hl he hz
  refine ⟨2^a*v-1,by omega,by omega,hs,?_⟩
  conv => lhs; rw [show h+e+a=(h+e+a-1)+1 by omega,iterate_succ_apply',hs]
  simp [shortcutStep]

theorem odd_run {H n : ℕ} (hd : 2^H ∣ n+1) : AllOddShortcutPrefix H n := by
  intro k hk
  obtain ⟨v,hv⟩ := (pow_dvd_pow 2 (show k+1 ≤ H from hk)).trans hd
  rw [pow_succ,mul_assoc] at hv
  have hp : 0 < 2*v := by
    by_contra! hh
    rw [show 2*v=0 by omega,mul_zero] at hv
    omega
  have h := all_odd_prefix k _ hp
  rw [←hv,Nat.add_sub_cancel,←mul_assoc,mul_right_comm] at h
  have hp' : 0 < 3^k*v := Nat.mul_pos (by positivity) (by omega)
  rw [h,Nat.even_iff]
  omega

/-- The even last parent cannot appear on the all-odd part of the first
    path. Thus any earlier meeting would contradict determinism. -/
theorem fresh {n h J : ℕ} (hc : Contact n h J) (ho : AllOddShortcutPrefix (h+J) n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ shortcutStep^[J] m=shortcutStep^[h] n ∧
      ∀ i < J, ∀ k ≤ h, shortcutStep^[i] m ≠ shortcutStep^[k] n := by
  obtain ⟨m,hm,hlt,hp,he⟩ := hc
  refine ⟨m,hm,hlt,he,?_⟩
  intro i hi k hk heq
  let r := J-1-i
  have h1 : r+i=J-1 := by unfold r; omega
  have h2 : r+k<h+J := by unfold r; omega
  rw [←h1,iterate_add_apply,heq,←iterate_add_apply] at hp
  exact ho _ h2 (by rw [hp]; simp)

private theorem congruences (H a e u N : ℕ) (ha : 0 < a) (hres : u ≡ 2^e+1 [MOD 3])
    (hu : 0 < u) :
    ∃ n > N, 3 ∣ n ∧ 2^H ∣ n+1 ∧ 2^e*(n+1) ≡ u-1 [MOD 3^a] := by
  have cp : Nat.Coprime (2^(e+H)) (3^a) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  obtain ⟨x,hx,hy⟩ := Nat.chineseRemainder cp 0 (u-1)
  obtain ⟨q,hq⟩ := Nat.modEq_zero_iff_dvd.mp hx
  let y := 2^H*(q+3^a*(N+2))
  have hge : N+2 ≤ y :=
    (Nat.le_mul_of_pos_left (N+2) (by positivity : 0<3^a)).trans
      ((Nat.le_add_left _ q).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have hc : 2^e*y ≡ u-1 [MOD 3^a] := by
    have eq : 2^e*y=x+3^a*(2^(e+H)*(N+2)) := by
      unfold y
      rw [hq,pow_add]
      ring
    rw [eq]
    exact ((Nat.ModEq.refl x).add (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_right _ (2^(e+H)*(N+2))))).trans (by simpa using hy)
  have h3 : 2^e*y ≡ 2^e*1 [MOD 3] := by
    have he : u-1 ≡ 2^e [MOD 3] := by
      unfold Nat.ModEq at *
      omega
    rw [mul_one]
    exact (hc.of_dvd (dvd_pow_self 3 (by omega : a≠0))).trans he
  have hr : y ≡ 1 [MOD 3] :=
    Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 3 2 by decide).pow_right e) h3
  have hy1 : y-1+1=y := by omega
  refine ⟨y-1,by omega,?_,by rw [hy1]; exact dvd_mul_right _ _,by rw [hy1]; exact hc⟩
  exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ y)).mp hr.symm

/-- One explicit congruence filter for each h, independent of the length
    of the subsequent all-odd extension. Any positive n passing it has a
    smaller positive predecessor via the even incoming edge. -/
theorem filter (h : ℕ) (hh : 0 < h) :
    ∃ e u : ℕ, 0 < e ∧ e ≤ 3*h+3 ∧ 0 < u ∧ u ≤ 2^e ∧ u ≡ 2^e+1 [MOD 3] ∧
      ∀ n : ℕ, 2^h ∣ n+1 → 2^e*(n+1) ≡ u-1 [MOD 3^(2*e)] →
        Contact n h (h+3*e) := by
  obtain ⟨w,e,u,hp,he,hb,hw,hu⟩ := choose_path hh
  refine ⟨e,u,he,hb,(bounds hp).1,(bounds hp).2,hu,?_⟩
  intro n hd hc
  have hg : 2^(e+2*e) < 3^(2*e) := by
    rw [show e+2*e=3*e by omega,pow_mul,pow_mul]
    exact Nat.pow_lt_pow_left (by decide) he.ne'
  rw [show h+3*e=h+e+2*e by omega]
  exact contact hp hw he hg hd hc

/-- Arbitrarily long odd runs, and a chosen first meeting at any h≥1.
    The initial point is a multiple of three. Its positive predecessors
    can only halve until they get there. -/
theorem every_length (h H N : ℕ) (hh : 0 < h) :
    ∃ n > N, 3 ∣ n ∧ AllOddShortcutPrefix H n ∧ AllOddShortcutPrefix h n ∧
      MeetsSmaller n ∧ ∃ J ≤ 10*h+9, ∃ m : ℕ, 0 < m ∧ m<n ∧
        shortcutStep^[J] m = shortcutStep^[h] n ∧
        ∀ i < J, ∀ k ≤ h, shortcutStep^[i] m ≠ shortcutStep^[k] n := by
  obtain ⟨e,u,he,hb,hu,_,hr,hc⟩ := filter h hh
  let J := h+3*e
  obtain ⟨n,hn,h3,hd,hm⟩ := congruences (H+h+J) (2*e) e u N (by omega) hr hu
  have ho := odd_run hd
  have hx : Contact n h J := hc n ((pow_dvd_pow 2 (by omega : h≤H+h+J)).trans hd) hm
  refine ⟨n,hn,h3,fun k hk => ho k (by omega),fun k hk => ho k (by omega),
    hx.smaller,J,by unfold J; omega,fresh hx ?_⟩
  exact fun k hk => ho k (by omega)

#print axioms filter
#print axioms every_length
#print axioms contact
#print axioms fresh
end CollatzConjecture.OddForkConstruction

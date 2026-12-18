import Collatz.Community.Ledger.OddForkSplit

/- Count only the stated progressions. No exclusion of other project
   tests is assumed. The small finite tail check is separate. -/
namespace CollatzConjecture.OddForkTally
open Function OddForkSplit
set_option autoImplicit false
set_option maxHeartbeats 1800000

def start (H q t : ℕ) := 2^H*(seed H q+3^16*t)-1
def count (H q : ℕ) := (2^(71-H)+3^16-seed H q)/3^16
def total (H : ℕ) := ((List.range 13).map (fun i => count H (i+1))).sum

theorem seed_bounds {H q : ℕ} (hq : 0<q) : 0<seed H q ∧ seed H q<3^16 := by
  refine ⟨?_,Nat.mod_lt _ (by decide)⟩
  have h3 : 3 ∣ 3^q := dvd_pow_self 3 hq.ne'
  by_contra! hz
  have h0 : seed H q=0 := Nat.eq_zero_of_le_zero hz
  have hc1 : Nat.Coprime 3 (21523361^(H+q+9)) :=
    (show Nat.Coprime 3 21523361 by decide).pow_right _
  have hd1 : 3 ∣ 21523361^(H+q+9)*(3^q+2^(q+1)*52) :=
    (show 3 ∣ 3^16 by decide).trans (Nat.dvd_of_mod_eq_zero h0)
  have hh := hc1.dvd_of_dvd_mul_left hd1
  have hd : 3 ∣ 2^(q+1)*52 := (Nat.dvd_add_iff_right h3).mpr hh
  have hc : Nat.Coprime 3 (2^(q+1)) := (show Nat.Coprime 3 2 by decide).pow_right _
  exact (by decide : ¬3 ∣ 52) (hc.dvd_of_dvd_mul_left hd)

private theorem start_eq {H q t : ℕ} (hq : 0<q) :
    start H q t+1=2^H*(seed H q+3^16*t) := by
  have h := (seed_bounds (H:=H) hq).1
  unfold start
  exact Nat.sub_add_cancel (show 0<2^H*(seed H q+3^16*t) by positivity)

theorem under {H q t : ℕ} (hh : H≤71) (hq : 0<q) :
    start H q t<2^71 ↔ t<count H q := by
  have hl := (seed_bounds (H:=H) hq).2
  have hb : 2^71=2^H*2^(71-H) := by rw [← pow_add,Nat.add_sub_of_le hh]
  rw [← Nat.succ_le_iff, Nat.succ_eq_add_one,start_eq hq,hb,
    Nat.mul_le_mul_left_iff (by positivity : 0<2^H)]
  unfold count
  rw [← Nat.succ_le_iff,Nat.le_div_iff_mul_le (by decide : 0<3^16),Nat.succ_mul,mul_comm t]
  omega

theorem membership {H n q : ℕ} (hh : 4≤H) (hl : H≤71) (hq : 0<q) (hu : q<14) :
    (2^H ∣ n+1 ∧ n<2^71 ∧ Split n q) ↔ ∃ t<count H q, n=start H q t := by
  constructor
  · rintro ⟨⟨v,hv⟩,hn,hs⟩
    have hc := (progression hq hu hh hv).mp hs
    have hr : v%3^16=seed H q := Eq.trans hc (Nat.mod_eq_of_lt (seed_bounds hq).2)
    have hm := Nat.mod_add_div v (3^16)
    rw [hr] at hm
    have he : n=start H q (v/3^16) := by
      unfold start
      rw [hm,← hv,Nat.add_sub_cancel]
    exact ⟨_,(under hl hq).mp (he ▸ hn),he⟩
  · rintro ⟨t,ht,rfl⟩
    have he := start_eq (H:=H) (t:=t) hq
    exact ⟨⟨_,he⟩,(under hl hq).mpr ht,(progression hq hu hh he).mpr
      (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm⟩

theorem unique {H q r i j : ℕ} (hh : 4≤H)
    (hq : 0<q) (hu : q<14) (hr : 0<r) (hv : r<14)
    (he : start H q i=start H r j) : q=r ∧ i=j := by
  have hs : ∀ q t, 0<q → q<14 → Split (start H q t) q := by
    intro k t hk ht
    apply (progression hk ht hh (start_eq hk)).mpr
    exact (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)).symm
  have ha := hs q i hq hu
  rw [he] at ha
  obtain rfl := disjoint ha (hs r j hr hv)
  have ht := congrArg (· + 1) he
  rw [start_eq hq,start_eq hq] at ht
  have := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^H) ht
  exact ⟨rfl,by omega⟩

theorem numbers : total 4=44566957461540 ∧ total 45=22 := by decide
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

/-- The only trajectory calculation in this file. The possible indices
    are bounded by the progression formula. No tail data are supplied. -/
private theorem finite_tail :
    ∀ a : Fin 13, ∀ i : Fin 2, i.val<count 45 (a.val+1) →
      let n := start 45 (a.val+1) i.val
      collatzStep^[1175] n=1 ∨ collatzStep^[1175] n=2 ∨ collatzStep^[1175] n=4 := by
  decide

theorem reaches_by {n q : ℕ} (hs : Split n q) (hu : n<2^71) (hd : 2^45 ∣ n+1) :
    ∃ j≤1177, collatzStep^[j] n=1 := by
  have hq := hs.1
  have hr := hs.2.1
  obtain ⟨i,hi,rfl⟩ := (membership (by decide : 4≤45) (by decide) hq hr).mp ⟨hd,hu,hs⟩
  have hi2 : i<2 := by
    have hb : count 45 q ≤ 2 := by unfold count; omega
    omega
  let a : Fin 13 := ⟨q-1,by omega⟩
  have he : a.val+1=q := by change q-1+1=q; omega
  have h := finite_tail a ⟨i,hi2⟩
  simp only [he] at h
  rcases h hi with h|h|h
  · exact ⟨1175,by decide,h⟩
  · refine ⟨1176,by decide,?_⟩
    rw [show 1176=Nat.succ 1175 by decide,iterate_succ_apply',h,collatzStep_two]
  · refine ⟨1177,by decide,?_⟩
    rw [show 1177=Nat.succ (Nat.succ 1175) by decide,iterate_succ_apply',
      iterate_succ_apply',h,collatzStep_four,collatzStep_two]

/-- The bound is attained in the q=11 progression at its second term. -/
theorem sharp :
    let n := start 45 11 1
    n=1542382315438964998143 ∧ 2^45 ∣ n+1 ∧ n<2^71 ∧ Split n 11 ∧
      ∀ j<1177, collatzStep^[j] n ≠ 1 := by
  intro n
  have hc := (membership (n:=n) (by decide : 4≤45) (by decide)
    (by decide : 0<11) (by decide)).mpr ⟨1,by decide,rfl⟩
  refine ⟨by unfold n; decide,hc.1,hc.2.1,hc.2.2,?_⟩
  have h : collatzStep^[1174] n=8 := by unfold n; decide
  intro j hj hj1
  by_cases hle : j≤1174
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd,add_comm,iterate_add_apply,hj1] at h
    have := iterate_one_mem d
    omega
  have h4 : collatzStep^[1175] n=4 := by
    rw [show 1175=Nat.succ 1174 by decide,iterate_succ_apply',h]
    decide
  have h2 : collatzStep^[1176] n=2 := by
    rw [show 1176=Nat.succ 1175 by decide,iterate_succ_apply',h4,collatzStep_four]
  rcases (show j=1175 ∨ j=1176 by omega) with rfl|rfl <;> omega

/-- Unconditional convergence for the two disjoint sets under discussion. -/
theorem combined {n : ℕ} (hu : n<2^71) (hd : 2^45 ∣ n+1)
    (hs : (∃ m, m<n ∧ ∃ j, j+1≤26 ∧ shortcutStep^[j] m=2*shortcutStep^[4] n) ∨
          ∃ q, Split n q) : ReachesOne n := by
  rcases hs with ⟨m,hm⟩|⟨q,hq⟩
  · obtain ⟨t,_,rfl,_⟩ := (FourthForkClock.fourteen hd hu).mp hm
    exact OddForkConvergence.reaches t hu
  · obtain ⟨j,_,hj⟩ := reaches_by hq hu hd
    exact ⟨j,hj⟩

#print axioms combined
#print axioms sharp
#print axioms membership
#print axioms unique
#print axioms numbers
#print axioms reaches_by
end CollatzConjecture.OddForkTally

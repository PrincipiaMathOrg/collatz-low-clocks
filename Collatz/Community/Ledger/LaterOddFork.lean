import Collatz.Community.Ledger.FirstForkClock

/- First contact at the end of at least two consecutive odd departures.
   The visitor can follow an arbitrary parity word. -/
namespace CollatzConjecture.FirstForkClock
open Function RepeatedBlockInverse
set_option autoImplicit false
set_option maxHeartbeats 1100000

/-- At a visit x ≡ -1 mod 9, exclude an approach through its immediate odd
    parent. A genuinely different approach from below must pay for at
    least five halvings in its last six steps. -/
theorem six {x m j : ℕ} (hx : 9 ∣ x+1) (hm : m < x)
    (h : shortcutStep^[j] m=x)
    (new : ∀ i < j, 3*shortcutStep^[i] m+1 ≠ 2*x) :
    ∃ i, j=i+6 ∧ (3*(shortcutStep^[i] m+1)=64*x+1 ∨ shortcutStep^[i] m=64*x) := by
  obtain ⟨a,ha,ea⟩ := peel h hm
  have e1 := ea.resolve_right (new a (by omega))
  obtain ⟨b,hb,eb⟩ := peel e1 (by omega)
  have e2 : shortcutStep^[b] m=4*x := by omega
  obtain ⟨c,hc,ec⟩ := peel e2 (by omega)
  have e3 : shortcutStep^[c] m=8*x := by
    rcases ec with h1|h1
    · omega
    · have h2 := triple (m:=m) (j:=c) rfl (by omega)
      omega
  obtain ⟨d,hd,ed⟩ := peel e3 (by omega)
  have e4 : shortcutStep^[d] m=16*x := by omega
  obtain ⟨e,he,ee⟩ := peel e4 (by omega)
  obtain ⟨f,hf,ef⟩ := peel (m:=m) (j:=e) rfl (by omega)
  exact ⟨f,by omega,by omega⟩

private theorem high {n h x i m : ℕ} (hm : m<n) (hg : 3^h*n ≤ 2^h*x)
    (hz : 64*x+1 ≤ 3*(shortcutStep^[i] m+1)) : h+8 ≤ shortcutOddCount i m := by
  by_contra! hlo
  have hu := ceiling (j:=i) (m:=m) (u:=h+7) (by omega)
  rw [pow_add,pow_add] at hu
  have hv := hu.trans (Nat.mul_le_mul_left _ (show m+1≤n from hm))
  have hp : 0 < 3^h*n := Nat.mul_pos (by positivity) (by omega)
  linarith only [hv,hg,hp,Nat.mul_le_mul_left (2^h) hz, Nat.zero_le (2^h)]

private theorem arith {n x m z : ℕ} (hx : 4*(x+1)=9*(n+1))
    (hz : 3*(z+1)=64*x+1) (hm : 1024*(z+1)=59049*(m+1)) :
    ∃ t : ℕ, n=62739+78732*t ∧ m=52223+65536*t := by
  have hd : 19683 ∣ 16*n+9 :=
    (show Nat.Coprime 19683 1024 by decide).dvd_of_dvd_mul_left ⟨m+1,by omega⟩
  have he : 16*n+9 ≡ 16*3690+9 [MOD 19683] :=
    (Nat.modEq_zero_iff_dvd.mpr hd).trans (by decide)
  have er := Nat.ModEq.cancel_left_of_coprime (show Nat.Coprime 19683 16 by decide)
    ((Nat.ModEq.refl 9).add_right_cancel he)
  have en : n%19683=3690 := er
  have em := Nat.mod_add_div n 19683
  rw [en] at em
  have eu : (n/19683)%4=3 := by omega
  have eg := Nat.mod_add_div (n/19683) 4
  rw [eu] at eg
  refine ⟨n/19683/4,?_⟩
  omega

/-- Any path ending with h≥2 consecutive odd steps obeys the input
    equation. The assumption on the incoming edge is necessary to avoid
    counting an earlier merger as a new one. -/
theorem late_necessary {n x m h j : ℕ} (hh : 2 ≤ h)
    (hx : 2^h*(x+1)=3^h*(n+1))
    (hm : m < n) (he : shortcutStep^[j] m=x)
    (new : ∀ i < j, 3*shortcutStep^[i] m+1 ≠ 2*x)
    (hj : j ≤ h+14) :
    h=2 ∧ j=16 ∧ ∃ t : ℕ, n=62739+78732*t ∧ m=52223+65536*t := by
  have cop : Nat.Coprime (3^h) (2^h) :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  have hv : 3^h ∣ x+1 := cop.dvd_of_dvd_mul_left ⟨n+1,hx⟩
  have hg : 3^h*n ≤ 2^h*x := by
    rw [mul_add,mul_add,mul_one,mul_one] at hx
    have := Nat.pow_le_pow_left (show 2≤3 by decide) h
    omega
  have hn : n ≤ x := Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2≤3 by decide) h)).trans hg)
    (by positivity)
  obtain ⟨i,hi,hs⟩ := six ((pow_dvd_pow 3 hh).trans hv) (hm.trans_le hn) he new
  have ha := high (i:=i) hm hg (by omega)
  have hb := shortcutOddCount_le i m
  have hi' : i=h+8 := by omega
  subst i
  have hu := full (show shortcutOddCount (h+8) m=h+8 by omega)
  have hd : 3^(h+8) ∣ shortcutStep^[h+8] m + 1 :=
    (((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _).dvd_of_dvd_mul_left ⟨m+1,hu⟩
  have hz : 3*(shortcutStep^[h+8] m+1)=64*x+1 := by
    rcases hs with hs|hs
    · exact hs
    · rw [pow_add,pow_add,hs] at hu
      have hp : 0 < 3^h*n := Nat.mul_pos (by positivity) (by omega)
      have hl := Nat.mul_le_mul_left (3^h*3^8) (show m+1 ≤ n from hm)
      exfalso
      linarith only [hu,hg,hp,hl,Nat.zero_le (2^h)]
  have hh' : h=2 := by
    by_contra hne
    have h27 : 27 ∣ x+1 := (pow_dvd_pow 3 (show 3≤h by omega)).trans hv
    have h9 : 9 ∣ shortcutStep^[h+8] m + 1 :=
      (pow_dvd_pow 3 (show 2≤h+8 by omega)).trans hd
    omega
  subst h
  exact ⟨rfl,by omega,arith hx hz hu⟩

def second : Block :=
  ⟨14,2815,by norm_num,by norm_num [shortcutSlope,shortcutStep,Nat.even_iff]⟩

theorem second_family (t : ℕ) :
    shortcutStep^[16] (52223+65536*t) = shortcutStep^[2] (62739+78732*t) ∧
    MeetsSmaller (62739+78732*t) := by
  let n := 62739+78732*t
  have ho : ¬Even n := by rw [Nat.even_iff]; unfold n; omega
  have h1 : shortcutStep n=94109+118098*t := by
    rw [shortcutStep,ite_eq_right ho]; unfold n; omega
  have h2 : ¬Even (shortcutStep n) := by rw [h1,Nat.even_iff]; omega
  have ex : shortcutStep^[2] n=141164+177147*t := by
    change shortcutStep (shortcutStep n)=_
    rw [shortcutStep,ite_eq_right h2,h1]; omega
  have es : shortcutSlope 2 n=9 := by simp [shortcutSlope,ho,h2]
  have ep : second.a=19683 := by norm_num [Block.a,second,shortcutSlope,shortcutStep,Nat.even_iff]
  have et : second.t = 3383 := by rfl
  have ef (x : ℕ) : second.F x = 3299*x+19427 := by
    unfold Block.F Block.c
    rw [ep,et,show second.r=2815 by rfl,show second.b=16384 by rfl]
  have e : second.F (shortcutStep^[2] n) = second.a * shortcutSlope 2 n * (2629+3299*t) := by
    rw [ex,es,ep,ef]; ring
  obtain ⟨_,m,_,hp,he,_⟩ := second.transfer (p:=n) (l:=2) (q:=2629+3299*t) (by unfold n; omega) e
  have em : m=52223+65536*t := by unfold n at hp; norm_num at hp; omega
  rw [em] at he
  exact ⟨he,second.smaller_prefix (l:=2) (n:=n) (by unfold n; omega) ⟨_,e⟩⟩

#print axioms six
#print axioms late_necessary
#print axioms second_family
end CollatzConjecture.FirstForkClock

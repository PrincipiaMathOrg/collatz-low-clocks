import Collatz.Community.Ledger.OddForkIncoming

/- At the cut before its final h odd departures a visitor from below
   lies in a narrow dyadic interval. Its high binary digits are forced. -/
namespace CollatzConjecture.OddForkWindow
open Function NegativePrefix OddForkIncoming
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem narrow {h k e u : ℕ} {w : List Bool} (p : Path w e u)
    (hw : w.length=h+e) (hc : (2^(h+k))^6*(2*h+1)<(3^h)^6) :
    2^k*u<2^e := by
  by_contra! hb
  have bad : (3^h*2^e)^6 < (3^h*2^e)^6 := calc
    _ ≤ (3^h*(2^k*u))^6 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hb) 6
    _ = (2^k)^6 * (3^h*u)^6 := by ring
    _ ≤ (2^k)^6 * ((2^(h+e))^6*(2*h+1)) := Nat.mul_le_mul_left _ (sixth p hw.symm)
    _ = (2^e)^6 * ((2^(h+k))^6*(2*h+1)) := by simp only [pow_add]; ring
    _ < (2^e)^6 * (3^h)^6 := Nat.mul_lt_mul_of_pos_left hc (by positivity)
    _ = _ := by ring
  exact Nat.lt_irrefl _ bad

/-- Read the incoming integer from the left. After the digits of n,
    k ones must intervene before the remaining low bits. -/
theorem window {h k e u z n : ℕ} {w : List Bool} (p : Path w e u)
    (hw : w.length=h+e) (hz : z+u=2^e*(n+1))
    (hc : (2^(h+k))^6*(2*h+1)<(3^h)^6) :
    k<e ∧ u<2^(e-k) ∧ z/2^(e-k)+1=2^k*(n+1) := by
  have ht := narrow p hw hc
  have hu := (bounds p).1
  have hk : k<e := by
    by_contra! he
    have := Nat.pow_le_pow_right (show 0<2 by decide) he
    exact (not_le_of_gt ht) (this.trans (Nat.le_mul_of_pos_right _ hu))
  have hp : 2^e=2^k*2^(e-k) := by rw [← pow_add,Nat.add_sub_of_le hk.le]
  rw [hp] at ht hz
  have hd : u<2^(e-k) := Nat.lt_of_mul_lt_mul_left ht
  rw [mul_right_comm] at hz
  have hpos : 0<2^k*(n+1) := by positivity
  let q := 2^k*(n+1)-1
  have hq : q+1=2^k*(n+1) := by unfold q; omega
  rw [← hq,add_mul,one_mul] at hz
  refine ⟨hk,hd,?_⟩
  have hdiv : z/2^(e-k)=q := Nat.div_eq_of_lt_le (by omega) (by rw [add_mul,one_mul]; omega)
  rw [hdiv,hq]

/-- In the inverse tree of -1 the separate negative cycle with
    magnitudes 5, 7 and 10 can never occur. -/
private theorem avoid {w e u} (p : Path w e u) : u≠5 ∧ u≠7 ∧ u≠10 := by
  induction p with
  | root => decide
  | dbl => omega
  | odd => omega

/-- A cut just before an odd step has odd defect u. The tiny odd
    defects 1 and 3 occur only at depths zero and three respectively. -/
theorem floor_nine {h e u : ℕ} {w : List Bool} (p : Path w e u)
    (hw : w.length=h+e) (hh : 2≤h) (ho : ¬Even u) : 9≤u := by
  have h1 : u≠1 := by
    intro hu
    have := unique p Path.root hu
    subst w
    simp at hw
    omega
  have h3 : u≠3 := by
    intro hu
    have p4 : Path [true,true] 2 4 := .dbl (.dbl .root rfl) rfl
    have := unique p (Path.odd (v:=3) p4 (by decide) rfl) hu
    subst w
    simp at hw
    have := (bounds p).2
    have hl : e≤1 := by omega
    have hb := Nat.pow_le_pow_right (show 0<2 by decide) hl
    omega
  rw [Nat.even_iff] at ho
  have := avoid p
  omega

/-- This applies to ANY arrival by the even edge from a smaller start,
    irrespective of the number of earlier steps or the visitor's parity word. -/
theorem forced {h k n m j : ℕ} (hh : 0<h) (hd : 2^h ∣ n+1) (hm : m<n)
    (he : shortcutStep^[j] m=2*shortcutStep^[h] n)
    (hc : (2^(h+k))^6*(2*h+1)<(3^h)^6) :
    ∃ r e, k<e ∧ (2≤h → k+4≤e) ∧ r+(h+e)=j+1 ∧ ¬Even (shortcutStep^[r] m) ∧
      shortcutStep^[r] m/2^(e-k)+1=2^k*(n+1) ∧
      2^(h+k) ∣ shortcutStep^[r] m/2^(e-k)+1 ∧ 2^e*n ≤ shortcutStep^[r] m := by
  obtain ⟨r,w,e,u,p,hw,_,hj,ho,hz⟩ := (arrival_iff hh hd hm).mp he
  obtain ⟨hk,_,hf⟩ := window p hw hz hc
  have hgap : 2≤h → k+4≤e := by
    intro h2
    have hu : ¬Even u := by
      have he2 : 2 ∣ 2^e*(n+1) := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : e≠0)) _
      rw [← hz] at he2
      rw [Nat.even_iff] at ho ⊢
      omega
    have h9 := floor_nine p hw h2 hu
    have ht := narrow p hw hc
    by_contra! hs
    have hl := Nat.pow_le_pow_right (show 0<2 by decide) (show e≤k+3 by omega)
    rw [pow_add] at hl
    have := Nat.mul_le_mul_left (2^k) h9
    omega
  refine ⟨r,e,hk,hgap,hj,ho,hf,?_,?_⟩
  · rw [hf,add_comm h k,pow_add]
    exact Nat.mul_dvd_mul_left _ hd
  · have := (bounds p).2
    rw [mul_add,mul_one] at hz
    omega

set_option exponentiation.threshold 600

/-- With 45 initial odd steps a new visitor through the even edge
    must at some point have a block of 70 consecutive ones and exceed 2^73. -/
theorem at45 {n m j : ℕ} (hd : 2^45 ∣ n+1) (hm : m<n)
    (he : shortcutStep^[j] m=2*shortcutStep^[45] n) :
    ∃ r e, 29≤e ∧ r+(45+e)=j+1 ∧ ¬Even (shortcutStep^[r] m) ∧
      shortcutStep^[r] m/2^(e-25)+1=2^25*(n+1) ∧
      2^70 ∣ shortcutStep^[r] m/2^(e-25)+1 ∧ 2^73 < shortcutStep^[r] m := by
  obtain ⟨r,e,_,hg,hj,ho,hf,h70,hb⟩ := forced (k:=25) (by decide) hd hm he (by decide)
  have he29 : 29≤e := hg (by decide)
  refine ⟨r,e,he29,hj,ho,hf,h70,?_⟩
  have hn := Nat.le_of_dvd (Nat.succ_pos n) hd
  have := (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (show 0<2 by decide) he29)).trans hb
  omega

#print axioms forced
#print axioms at45
end CollatzConjecture.OddForkWindow

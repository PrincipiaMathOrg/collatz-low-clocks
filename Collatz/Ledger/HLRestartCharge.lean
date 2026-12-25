import Collatz.Ledger.HLRestartDepth

/-!
# Nonzero centered mass between arbitrary unit runs

No bound on the length of the intervening word is required.
A visitor with infinitely many 2s and arbitrarily long unit runs
realizes every needed prime aperiodicity automatically.
-/

namespace CollatzConjecture.HLRestartCharge

open HLScopeFilter HLScopeRange HLPriority HLGridBound HLPrimePacket
open HLRestartSpike (Ones)
open HLRestartFlats (Interior Reaches)
open HLRestartCenter (Clears)
open HLForcedReset HLRestartAffine

variable {e f x y s : Seq} {l m i j n a b q r t C M K : ℕ} {D : ℕ → ℤ}

def Rich (e : Seq) : Prop := ∀ n, ∃ i, Interior e i n

def Often (e : Seq) : Prop := ∀ n, ∃ i ≥ n, e i=2

def Charge (m : ℕ) (e : Seq) : Prop :=
  ∀ B, ∃ i n, B ≤ i ∧ Ones e (i-B) B ∧ Ones e (i+n) B ∧
    ¬ (m:ℤ) ∣ pulse (drop e i) n

theorem Charge.rich (w : Charge m e) : Rich e := by
  intro n
  obtain ⟨i,j,h,g,_⟩ := w (2*n)
  exact ⟨i-n,by omega,fun k v t => g k (by omega) (by omega)⟩

theorem Rich.tail (h : Rich e) (j : ℕ) : Rich (drop e j) := by
  intro n
  obtain ⟨i,u,a⟩ := h (n+j)
  refine ⟨i-j,by omega,fun k v t => ?_⟩
  exact a (j+k) (by omega) (by omega)

theorem Rich.pre (h : Rich (drop e j)) : Rich e := by
  intro n
  obtain ⟨i,u,a⟩ := h n
  refine ⟨j+i,by omega,fun k v t => ?_⟩
  have p := a (k-j) (by omega) (by omega)
  rwa [drop,Nat.add_sub_of_le (by omega : j ≤ k)] at p

theorem Rich.cross (h : Rich e) (p : Reaches x e y f a b) : Rich f := by
  intro n
  obtain ⟨_,p⟩ := p
  obtain ⟨m,t⟩ := p n
  obtain ⟨i,u⟩ := h m
  exact ⟨i,(t i u).1⟩

theorem separate [Fact l.Prime] (two : (2:ZMod l) ≠ 0)
    (h : Rich f) (tw : Often f) : HLResidue.Aperiodic l f := by
  apply (increments two).mpr
  let V := fun i => (2:ZMod l)^f i
  have no {i j : ℕ} (lt : i<j) (eq : ∀ n, V (i+n)=V (j+n)) : False := by
    let d := j-i
    have pos : 0<d := by unfold d; omega
    obtain ⟨a,z,t⟩ := tw i
    obtain ⟨m,u,g⟩ := h (a+d)
    have rep (k : ℕ) : V a=V (a+d*k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have b := eq (a-i+d*k)
        rw [Nat.mul_succ]
        exact ih.trans (by
          rw [show i+(a-i+d*k)=a+d*k by omega,
            show j+(a-i+d*k)=a+(d*k+d) by unfold d; omega] at b
          exact b)
    have r := Nat.mod_lt (m-a) pos
    have p := Nat.mod_add_div (m-a) d
    have y := g (a+d*((m-a)/d)) (by omega) (by omega)
    have v := rep ((m-a)/d)
    unfold V at v
    rw [y,t,pow_one,pow_two] at v
    have bad : (2:ZMod l)=1 := mul_left_cancel₀ two (v.trans (mul_one _).symm)
    have : (1:ZMod l)=0 := add_left_cancel
      (show (1:ZMod l)+1=1+0 by rw [one_add_one_eq_two,bad,add_zero])
    exact one_ne_zero this
  intro i j eq
  exact le_antisymm (le_of_not_gt (fun t => no t (fun n => (eq n).symm)))
    (le_of_not_gt (fun t => no t eq))

theorem mass (hx : Marks x e) (i n : ℕ) :
    pulse (drop e i) n = (2:ℤ)^date (drop e i) n*((x (i+n):ℤ)+1)-
      3^n*((x i:ℤ)+1) := by
  have t := offset_eq (show Marks (drop x i) (drop e i) from HLScopeCommon.shift hx i) n
  simp only [drop,Nat.add_zero] at t
  have u := congrArg (fun a : ℕ => (a:ℤ)) t
  push_cast at u
  unfold pulse
  rw [mul_add,mul_add,mul_one,mul_one,u]
  ring

theorem Charge.no_clear (h : Charge m e) (hx : Marks x e) (c2 : m.Coprime 2)
    (c3 : m.Coprime 3) (cl : Clears x e 1 m) : False := by
  obtain ⟨B,g⟩ := cl
  obtain ⟨i,n,lo,p,s,z⟩ := h (2*B)
  have a := g (i-B) ⟨by omega,fun k x y => p k (by omega) (by omega)⟩
  have b := g (i+n+B) ⟨by omega,fun k x y => s k (by omega) (by omega)⟩
  rw [one_mul] at a b
  have v : m ∣ x i+1 := by
    apply (c2.pow_right B).dvd_of_dvd_mul_left
    have y := HLRestartPadic.flat hx (i:=i-B) (n:=B)
      (fun j x y => p j (by omega) (by omega))
    rw [Nat.sub_add_cancel (by omega : B ≤ i)] at y
    rw [y]
    exact dvd_mul_of_dvd_right a _
  have w : m ∣ x (i+n)+1 := by
    apply (c3.pow_right B).dvd_of_dvd_mul_left
    rw [←HLRestartPadic.flat hx (i:=i+n) (n:=B) (fun j x y => s j (by omega) (by omega))]
    exact dvd_mul_of_dvd_right b _
  apply z
  rw [mass hx]
  exact dvd_sub (dvd_mul_of_dvd_right (by exact_mod_cast w) _)
    (dvd_mul_of_dvd_right (by exact_mod_cast v) _)

theorem no_path [Fact l.Prime] (two : (2:ZMod l) ≠ 0) (co : l.Coprime 3)
    (h : (HLRestartDepth.test two co K M).holds e)
    (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (bd : Bounded e) (w : Charge (l^M) e) (tw : Often f)
    (ab : l ∣ a) (cb : l.Coprime b) (p : Path e f s D a b r C)
    (bq : b=q*3^t) (start : (q:ℤ) ∣ (a:ℤ)*2^r*x 0+D 0) : False := by
  obtain ⟨i,z,v⟩ := HLRestartSmooth.opening p hx u bq start
  have hy := HLScopeCommon.shift hx i
  have un := HLScopeCommon.unb_shift hx u i
  have path := HLRestartSmooth.tail p i
  obtain ⟨y,hm,_,_,a⟩ := path.visitor hy un (z:=z) v
  have rich : Rich f := ((w.rich.tail i).cross (HLRestartFlats.contacts path hy hm a).1).pre
  exact w.no_clear hx ((HLRestartPadic.coprime two).pow_left M) (co.pow_left M)
    (HLRestartDepth.at_path two co h hx u bd (separate two3 rich tw) (separate two rich tw)
      ab cb p bq start)

#print axioms Charge.rich
#print axioms Rich.cross
#print axioms separate
#print axioms mass
#print axioms Charge.no_clear
#print axioms no_path

end CollatzConjecture.HLRestartCharge

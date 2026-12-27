import Collatz.Ledger.HLRestartPalette

/-!
# Prefer long unit runs with a fixed right buffer beyond the 2

This keeps the previous long-run restart conclusions. When the
extra property is unavailable, fall back to the modulus priority.
A centered substitution with any 2,3-smooth denominator needs
no opening condition on the original mark.
-/

namespace CollatzConjecture.HLRestartPads

open HLScopeFilter HLScopeRange HLPriority HLRestartPrice HLGridBound
open HLPrimePacket HLForcedReset HLRestartAffine
open HLRestartSpike (Ones)
open HLFlatPrimitive (Twos)

variable {e f x g m y s : Seq} {L : List Test} {D : ℕ → ℤ}
variable {a b r t q i n C K H N : ℕ}

def Pad (H : ℕ) (e : Seq) : Prop :=
  ∀ n, ∃ i, n ≤ i ∧ Ones e i n ∧ e (i+n)=2 ∧ Ones e (i+n+1) H

theorem Pad.twos (h : Pad H e) : Twos e := by
  intro n
  obtain ⟨i,l,u,w,_⟩ := h n
  exact ⟨i,l,u,w⟩

theorem Pad.tail (h : Pad H e) (j : ℕ) : Pad H (drop e j) := by
  intro n
  obtain ⟨i,l,u,t,v⟩ := h (j+n)
  refine ⟨i,by omega,fun k x y => u _ (by omega) (by omega),?_,
    fun k x y => v _ (by omega) (by omega)⟩
  rwa [drop,show j+(i+n)=i+(j+n) by omega]

theorem Pad.pre (h : Pad H e) (d : ℕ) : Pad H (cons d e) := by
  intro n
  obtain ⟨i,l,u,t,v⟩ := h n
  have eq (k : ℕ) (w : 1≤k) : cons d e k=e (k-1) := by
    cases k with
    | zero => omega
    | succ k => rfl
  refine ⟨i+1,by omega,fun k x y => ?_,?_,fun k x y => ?_⟩
  · rw [eq _ (by omega)]
    exact u _ (by omega) (by omega)
  · rwa [eq _ (by omega),show i+1+n-1=i+n by omega]
  rw [eq _ (by omega)]
  exact v _ (by omega) (by omega)

def gate (H : ℕ) : Test :=
  HLFlatPrimitive.gate (fun e => Bounded e ∧ Pad H e) (by
    rintro e ⟨⟨B,c⟩,w⟩ i
    exact ⟨⟨B,fun n => c (i+n)⟩,w.tail i⟩)

open Classical in
noncomputable def test (K N H : ℕ) : Test :=
  if Available (gate H).holds then gate H else HLRestartModuli.test K N

theorem stable (K N H : ℕ) : Prefix (test K N H) := by
  unfold test
  split
  · exact fun h j => ⟨h.1.cons j,HLScopeAdaptive.bounded_cons h.2.1 j,h.2.2.pre j⟩
  exact HLRestartModuli.stable K N

theorem selected (h : Preferred (test K N H) L m g) (mem : test K N H ∈ L)
    (w : keep (tests L) g e) (av : Available (gate H).holds) :
    Twos e ∧ Bounded e ∧ Pad H e := by
  unfold test at h mem
  simp only [av,↓reduceIte] at h mem
  exact w _ (by simp [tests,mem]) (h.priority av)

theorem kept (pos : 0<N) (h : Preferred (test K N H) L m g)
    (mem : test K N H ∈ L) (le : 2 ≤ K)
    (w : keep (tests L) g e) (hx : Marks x e) (esc : HasUnboundedOrbit (x 0)) :
    HLLevelEscape.Kept K x e := by
  by_cases av : Available (gate H).holds
  · obtain ⟨t,b,_⟩ := selected h mem w av
    refine ⟨⟨HLTwosPriority.not_packet t,HLTwosPriority.not_mixed t,fun u => (u b).elim,
      fun _ _ => ⟨b,HLTwosPriority.good t⟩,fun u => (u b).elim,fun u => (u b).elim⟩,
      ?_,fun _ {_ _ _ _ _ _ _ _ _} _ _ _ _ => t⟩
    intro _ c
    obtain ⟨f,s,D,t',_,_,z,l⟩ := HLFlatLevels.path (a:=11) (b:=1) c (by decide) (by decide)
      (fun _ => HLLevelEleven.read)
    exact l.absent t
  unfold test at h mem
  simp only [av,↓reduceIte] at h mem
  exact HLRestartModuli.kept pos h mem le w hx esc

theorem required (h : Preferred (test K N H) L m g) (mem : test K N H ∈ L)
    (w : keep (tests L) g e) (hy : Marks y f) (bd : Bounded f) (v : Pad H f) : Pad H e :=
  (selected h mem w ⟨y,f,hy,HLRestartDecode.unbounded hy (HLTwosPriority.good (k:=0) v.twos),
    v.twos,bd,v⟩).2.2

#print axioms Pad.twos
#print axioms Pad.tail
#print axioms stable
#print axioms selected
#print axioms kept
#print axioms required

theorem scaled (hx : Marks x e) (k : Cut (center a b) e f i) :
    (2:ℤ)^date e i*((a:ℤ)*(x i+1)) =
      3^i*((a:ℤ)*(x 0+1))+(b:ℤ)*pulse f i := by
  have t := ((center_cut _ _ _ _ _).mp k).2
  have y := HLRestartCharge.mass hx 0 i
  rw [show drop e 0=e by funext n; simp [drop],zero_add] at y
  rw [t,y]
  ring

theorem entry_two (hx : Marks x e) (k : Cut (center a (2^r*3^t)) e f i) (lo : r ≤ i) :
    2^r ∣ a*(x 0+1) := by
  have d : (2:ℤ)^r ∣ (2:ℤ)^date e i*((a:ℤ)*(x i+1)) :=
    dvd_mul_of_dvd_left (pow_dvd_pow _ (lo.trans (hx.inc.id_le _))) _
  have q := scaled hx k
  push_cast at q
  rw [q] at d
  have w : (2:ℤ)^r ∣ ((2:ℤ)^r*3^t)*pulse f i :=
    dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have z := (dvd_add_left w).mp d
  apply ((show (2:ℕ).Coprime 3 by decide).pow_left r |>.pow_right i).dvd_of_dvd_mul_left
  exact_mod_cast z

theorem entry_three (hx : Marks x e) (k : Cut (center a (2^r*3^t)) e f i) (lo : t ≤ i) :
    3^t ∣ a*(x i+1) := by
  have q := scaled hx k
  push_cast at q
  have d : (3:ℤ)^t ∣ (2:ℤ)^date e i*((a:ℤ)*(x i+1)) := by
    rw [q]
    exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ lo) _)
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  apply ((show (3:ℕ).Coprime 2 by decide).pow_left t |>.pow_right (date e i)).dvd_of_dvd_mul_left
  exact_mod_cast d

theorem cuts (h : Preferred (test K N H) L m g) (mem : test K N H ∈ L)
    (w : keep (tests L) g e) (hx : Marks x e) (esc : HasUnboundedOrbit (x 0))
    (p : ∀ j, 0<f j) (b : Bounded f) (v : Pad H f) (ap : 0<a)
    (co : ∀ n, ∃ i ≥ n, Cut (center a (2^r*3^t)) e f i) : Pad H e := by
  obtain ⟨i,l,k⟩ := co t
  have suffix (n : ℕ) : ∃ j ≥ n, Cut (center a (2^r*3^t)) (drop e i) (drop f i) j := by
    obtain ⟨j,r,m⟩ := co (i+n)
    rw [←Nat.add_sub_of_le (by omega : i ≤ j)] at m
    exact ⟨j-i,by omega,k.next m⟩
  obtain ⟨j,s,b₀⟩ := suffix r
  have hy : Marks (drop x i) (drop e i) := HLScopeCommon.shift hx i
  have dv : 2^r*3^t ∣ a*(drop x i 0+1) := by
    apply ((show (2:ℕ).Coprime 3 by decide).pow_left r |>.pow_right t).mul_dvd_of_dvd_of_dvd
    · exact entry_two hy b₀ s
    simpa [drop] using entry_three hx k l
  obtain ⟨y,u,_,_⟩ := center_visitor hy (HLScopeCommon.unb_shift hx esc i)
    (f:=drop f i) (fun j => p (i+j)) ap (by positivity) dv (fun n => by
      obtain ⟨j,q,m⟩ := suffix n
      exact ⟨j,q,(center_cut _ _ _ _ _).mp m⟩)
  obtain ⟨B,r⟩ := b
  exact required h mem w u ⟨B,fun j => r (i+j)⟩ (v.tail i)

#print axioms scaled
#print axioms entry_two
#print axioms entry_three
#print axioms cuts

end CollatzConjecture.HLRestartPads

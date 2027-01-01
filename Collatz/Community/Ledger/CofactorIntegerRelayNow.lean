import Collatz.Community.Ledger.UniversalIntegerRelay

namespace CollatzConjecture.CofactorIntegerRelayNow
open Function TriplingNineStackedThree
open UniversalIntegerRelay (K D A F f W)
open private C0 C1 C2 C3 C4 C5 atom0 atom1 atom2 atom3 atom4 atom5
  mod6 power_split sameLabel from Collatz.Community.Ledger.PureIntegerRelayTail
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000

def M (c h : ℕ) := c*2^h-1
def C (c s h : ℕ) := K (h+s)*(c*2^h)-D (h+s)

/-- The frozen six affine atoms admit any unit cofactor, at the
correspondingly shifted mod-nine phase, not just powers of two. -/
theorem donor (c s h : ℕ) (hh : 64≤h) (phase : c%9=(2:ℕ)^s%9) :
    0<C c s h ∧ C c s h%9=1 ∧ W (C c s h)=f (h+s)*C c s h ∧
    ∃ cl pl cu pu : ℕ,
      shortcutStep^[cl] (C c s h)=shortcutStep^[pl] (M c h) ∧
      shortcutStep^[cu] (9*C c s h-1)=shortcutStep^[pu] (M c (h-7)) := by
  let w := c*(2:ℕ)^(h-64)
  have hp : c*2^h=2^64*w := by
    rw [power_split hh]
    dsimp [w]
    ring
  have hj : c*2^(h-7)=2^57*w := by
    have hpow : (2:ℕ)^(h-7)=2^57*2^(h-64) := by
      rw [←pow_add]
      congr 1
      omega
    rw [hpow]
    dsimp [w]
    ring
  have hmod : w%9=(2:ℕ)^(s+(h-64))%9 := calc
    _=(c%9 * ((2:ℕ)^(h-64)%9))%9 := by dsimp [w];exact Nat.mul_mod _ _ _
    _=((2:ℕ)^s%9 * ((2:ℕ)^(h-64)%9))%9 := by rw [phase]
    _=_ := by
      simpa only [pow_add] using (Nat.mul_mod ((2:ℕ)^s) (2^(h-64)) 9).symm
  have cases : (h+s)%6=0 ∨ (h+s)%6=1 ∨ (h+s)%6=2 ∨ (h+s)%6=3 ∨ (h+s)%6=4 ∨ (h+s)%6=5 := by omega
  rcases cases with ph|ph|ph|ph|ph|ph
  · have hr : w%9=4 := by
      rw [hmod,mod6,show (s+(h-64))%6=2 by omega]
      decide
    let v := w/9
    have hw : w=4+9*v := by dsimp [v];omega
    have eq : C c s h=C0 v := by
      unfold C
      rw [show K (h+s)=8192 by simp [K,ph],show D (h+s)=325 by simp [D,ph],hp,hw]
      unfold C0
      omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom0 v
    rw [eq]
    refine ⟨pos,unit,?_,21,8,40,20,?_,?_⟩
    · simpa only [f,ph] using fee
    · unfold M;rw [hp,hw];exact lo
    · unfold M;rw [hj,hw];exact hi
  · have hr : w%9=8 := by
      rw [hmod,mod6,show (s+(h-64))%6=3 by omega]
      decide
    let v := w/9
    have hw : w=8+9*v := by dsimp [v];omega
    have eq : C c s h=C1 v := by
      unfold C
      rw [show K (h+s)=786432 by simp [K,ph],show D (h+s)=2741 by simp [D,ph],hp,hw]
      unfold C1
      omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom1 v
    rw [eq]
    refine ⟨pos,unit,?_,32,14,51,26,?_,?_⟩
    · simpa only [f,ph] using fee
    · unfold M;rw [hp,hw];exact lo
    · unfold M;rw [hj,hw];exact hi
  · have hr : w%9=7 := by
      rw [hmod,mod6,show (s+(h-64))%6=4 by omega]
      decide
    let v := w/9
    have hw : w=7+9*v := by dsimp [v];omega
    have eq : C c s h=C2 v := by
      unfold C
      rw [show K (h+s)=196608 by simp [K,ph],show D (h+s)=1541 by simp [D,ph],hp,hw]
      unfold C2
      omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom2 v
    rw [eq]
    refine ⟨pos,unit,?_,28,12,47,24,?_,?_⟩
    · simpa only [f,ph] using fee
    · unfold M;rw [hp,hw];exact lo
    · unfold M;rw [hj,hw];exact hi
  · have hr : w%9=5 := by
      rw [hmod,mod6,show (s+(h-64))%6=5 by omega]
      decide
    let v := w/9
    have hw : w=5+9*v := by dsimp [v];omega
    have eq : C c s h=C3 v := by
      unfold C
      rw [show K (h+s)=786432 by simp [K,ph],show D (h+s)=2741 by simp [D,ph],hp,hw]
      unfold C3
      omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom3 v
    rw [eq]
    refine ⟨pos,unit,?_,32,14,51,26,?_,?_⟩
    · simpa only [f,ph] using fee
    · unfold M;rw [hp,hw];exact lo
    · unfold M;rw [hj,hw];exact hi
  · have hr : w%9=1 := by
      rw [hmod,mod6,show (s+(h-64))%6=0 by omega]
      decide
    let v := w/9
    have hw : w=1+9*v := by dsimp [v];omega
    have eq : C c s h=C4 v := by
      unfold C
      rw [show K (h+s)=196608 by simp [K,ph],show D (h+s)=1541 by simp [D,ph],hp,hw]
      unfold C4
      omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom4 v
    rw [eq]
    refine ⟨pos,unit,?_,28,12,47,24,?_,?_⟩
    · simpa only [f,ph] using fee
    · unfold M;rw [hp,hw];exact lo
    · unfold M;rw [hj,hw];exact hi
  · have hr : w%9=2 := by
      rw [hmod,mod6,show (s+(h-64))%6=1 by omega]
      decide
    let v := w/9
    have hw : w=2+9*v := by dsimp [v];omega
    have eq : C c s h=C5 v := by
      unfold C
      rw [show K (h+s)=1024 by simp [K,ph],show D (h+s)=142 by simp [D,ph],hp,hw]
      unfold C5
      omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom5 v
    rw [eq]
    refine ⟨pos,unit,?_,15,5,34,17,?_,?_⟩
    · simpa only [f,ph] using fee
    · unfold M;rw [hp,hw];exact lo
    · unfold M;rw [hj,hw];exact hi

theorem exact_price (c s h : ℕ) (hh : 64≤h) (phase : c%9=(2:ℕ)^s%9) :
    W (C c s h)=81000*(A (h+s)*(c*2^h)-F (h+s)) := by
  rw [(donor c s h hh phase).2.2.1]
  have cases : (h+s)%6=0 ∨ (h+s)%6=1 ∨ (h+s)%6=2 ∨ (h+s)%6=3 ∨ (h+s)%6=4 ∨ (h+s)%6=5 := by omega
  rcases cases with ph|ph|ph|ph|ph|ph <;>
    simp only [C,K,D,f,A,F,ph] <;> omega

theorem cheaper (c s h : ℕ) (hc : 0<c) (hh : 71≤h) (phase : c%9=(2:ℕ)^s%9) :
    W (C c s (h-7))<W (C c s h) := by
  rw [exact_price c s (h-7) (by omega) phase,exact_price c s h (by omega) phase]
  have hp : c*2^h=128*(c*2^(h-7)) := by rw [power_split (by omega : 7≤h)];ring
  have floor : 1≤c*2^(h-7) := by have hh := Nat.mul_pos hc (Nat.two_pow_pos (h-7));omega
  rw [hp]
  have cases : (h+s)%6=0 ∨ (h+s)%6=1 ∨ (h+s)%6=2 ∨ (h+s)%6=3 ∨ (h+s)%6=4 ∨ (h+s)%6=5 := by omega
  rcases cases with ph|ph|ph|ph|ph|ph
  · have ph' : (h-7+s)%6=5 := by omega
    simp only [A,F,ph,ph']
    omega
  · have ph' : (h-7+s)%6=0 := by omega
    simp only [A,F,ph,ph']
    omega
  · have ph' : (h-7+s)%6=1 := by omega
    simp only [A,F,ph,ph']
    omega
  · have ph' : (h-7+s)%6=2 := by omega
    simp only [A,F,ph,ph']
    omega
  · have ph' : (h-7+s)%6=3 := by omega
    simp only [A,F,ph,ph']
    omega
  · have ph' : (h-7+s)%6=4 := by omega
    simp only [A,F,ph,ph']
    omega

/-- The arbitrary-cofactor physical label edge, no assumption about
eventual convergence of the cofactor's terminal orbit. -/
theorem label_edge {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {X : ℕ} (below : TriplingAgreementBelowWith W P X)
    (c s h : ℕ) (hh : 64≤h) (phase : c%9=(2:ℕ)^s%9)
    (paid : W (C c s h)<W X) : P (M c h) ↔ P (M c (h-7)) := by
  obtain ⟨pos,unit,fee,cl,pl,cu,pu,lo,hi⟩ := donor c s h hh phase
  exact (sameLabel inv lo).symm.trans ((below _ pos unit paid).trans (sameLabel inv hi))

theorem tail {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {X : ℕ} (below : TriplingAgreementBelowWith W P X)
    (c s h : ℕ) (hc : 0<c) (hh : 57≤h) (phase : c%9=(2:ℕ)^s%9)
    (paid : 64≤h → W (C c s h)<W X) :
    ∃ j, 57≤j ∧ j≤63 ∧ j%7=h%7 ∧ (P (M c h) ↔ P (M c j)) := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases stop : h<64
    · exact ⟨h,hh,by omega,rfl,Iff.rfl⟩
    · have h64 : 64≤h := by omega
      have edge := label_edge inv below c s h h64 phase (paid h64)
      obtain ⟨j,hj,hj',hm,he⟩ := ih (h-7) (by omega) (by omega) (fun ht =>
        (cheaper c s h hc (by omega) phase).trans (paid h64))
      exact ⟨j,hj,hj',by omega,edge.trans he⟩


theorem tower (c h : ℕ) (hc : 0<c) :
    shortcutStep^[h] (M c h)=c*3^h-1 := by
  unfold M
  simpa only [Nat.mul_comm] using run h c hc

/-- The seven genuinely new finite cofactor-seven terminals. -/
theorem seven_terminal (h : ℕ) (hl : 57≤h) (hu : h≤63) :
    shortcutStep^[(if h=57 then 423 else h+442)] (M 7 h)=1 := by
  interval_cases h <;> decide +kernel

theorem seven_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {X : ℕ} (below : TriplingAgreementBelowWith W P X)
    (h : ℕ) (hh : 57≤h) (paid : 64≤h → W (C 7 4 h)<W X) :
    P (7*3^h-1) ↔ P 1 := by
  obtain ⟨j,jl,ju,_,edge⟩ := tail inv below 7 4 h (by decide) hh (by decide) paid
  have endLabel := sameLabel inv (j:=0) (b:=1) (seven_terminal j jl ju)
  exact (sameLabel inv (j:=0) (b:=7*3^h-1) (tower 7 h (by decide))).symm.trans (edge.trans endLabel)

#print axioms donor
#print axioms exact_price
#print axioms cheaper
#print axioms label_edge
#print axioms tail
#print axioms tower
#print axioms seven_terminal
#print axioms seven_paid
end CollatzConjecture.CofactorIntegerRelayNow

import Collatz.Community.Ledger.TowerClockChart
import Collatz.Community.Ledger.TowerDescentPlacement
import Collatz.Community.Ledger.OrdinaryAffineMeetingClocks

/-!
# Original row 262's literal distance-two pair

At a start three below a long power-of-two multiple, the two signed prefixes
reach a common-cofactor tower pair. One arm grows through the entire prefix,
which obstructs a strict return to any smaller literal distance-two pair.
One final ordinary prefix realizes the exact meeting clock at every height.
-/
namespace CollatzConjecture.OriginalGapTwoMeetingDescent

open Function
open TriplingProfile214ThickOriginalS (T odd_step even_step odd_run_endpoint odd_run_survives)
open private linear_class division_class from Collatz.Community.Ledger.TowerDescentPlacement

private theorem factor (g w : ℕ) : 2^(g+3)*w=8*(2^g*w) := by rw [pow_add];ring

private theorem head {n m : ℕ} (mp : 0 < m) (form : n+3=8*m) :
    T n=12*m-4 ∧ T^[2] n=6*m-2 ∧ T^[3] n=3*m-1 := by
  have lo : T n=12*m-4 := by rw [show n=2*(4*m-2)+1 by omega,odd_step];omega
  have mid : T^[2] n=6*m-2 := by
    change T (T n)=_
    rw [lo,show 12*m-4=2*(6*m-2) by omega,even_step]
  refine ⟨lo,mid,?_⟩
  change T (T^[2] n)=_
  rw [mid,show 6*m-2=2*(3*m-1) by omega,even_step]

/-- Every height gives the same two actual tower endpoints. -/
theorem endpoints {g w n : ℕ} (wp : 0<w) (form : n+3=2^(g+3)*w) :
    T^[g+3] n=3^(g+1)*w-1 ∧ T^[g+3] (n+2)=9*(3^(g+1)*w)-1 := by
  have lo := (head (Nat.mul_pos (by positivity) wp) (form.trans (factor g w))).2.2
  constructor
  · rw [iterate_add_apply,lo,show 3*(2^g*w)=2^g*(3*w) by ring,
      odd_run_endpoint g (3*w) (by positivity),pow_succ]
    congr 1;ring
  · rw [show n+2=2^(g+3)*w-1 by omega,odd_run_endpoint _ _ wp]
    congr 1
    rw [show g+3=(g+1)+2 by omega,pow_add];ring

/-- The upper endpoint has stayed above both entries of every smaller pair. -/
theorem upper_floor {g w n j : ℕ} (wp : 0<w) (form : n+3=2^(g+3)*w) (jpre : j≤g+3) :
    n+2≤T^[j] (n+2) := by
  simpa only [show n+2=2^(g+3)*w-1 by omega] using odd_run_survives (g+3) w wp j jpre

/-- The lower clock is unrestricted, and either orientation is allowed. -/
theorem smaller_requires {g w n c i j : ℕ} (wp : 0<w) (form : n+3=2^(g+3)*w) (lt : c<n)
    (hit : (T^[i] n=c ∧ T^[j] (n+2)=c+2) ∨ (T^[i] n=c+2 ∧ T^[j] (n+2)=c)) : g+3<j := by
  by_contra! pre
  have := upper_floor wp form pre
  rcases hit with h|h <;> omega

private theorem close {a : ℕ} (phase : a%256=147) : let q:=a/256
    T^[7] (a-1)=94+162*q ∧ T^[7] (9*a-1)=31+54*q ∧
    T^[8] (a-1)=47+81*q ∧ T^[8] (9*a-1)=47+81*q := by
  let q:=a/256
  have decomp : a=147+256*q := by have := Nat.mod_add_div a 256;omega
  have lo := shortcutIterate_add_pow 7 146 (2*q)
  have hi := shortcutIterate_add_pow 7 1322 (18*q)
  have l : T^[7] 146=94 ∧ shortcutSlope 7 146=81 := by decide +kernel
  have r : T^[7] 1322=31 ∧ shortcutSlope 7 1322=3 := by decide +kernel
  have x : T^[7] (a-1)=94+162*q := by
    rw [show a-1=146+2^7*(2*q) by omega,lo,l.1,l.2];omega
  have y : T^[7] (9*a-1)=31+54*q := by
    rw [show 9*a-1=1322+2^7*(18*q) by omega,hi,r.1,r.2];omega
  refine ⟨x,y,?_,?_⟩
  · change T (T^[7] (a-1))=_
    rw [x,show 94+162*q=2*(47+81*q) by omega,even_step]
  · change T (T^[7] (9*a-1))=_
    rw [y,show 31+54*q=2*(15+27*q)+1 by omega,odd_step];omega

/-- The first equal-clock meeting occurs exactly eight ordinary steps after
exhausting the common binary grade. -/
theorem first {g w n : ℕ} (wp : 0<w) (form : n+3=2^(g+3)*w) (phase : (3^(g+1)*w)%256=147) :
    TowerClockChart.FirstPair n (n+2) (g+11) (47+81*((3^(g+1)*w)/256)) := by
  obtain ⟨low,high⟩ := endpoints wp form
  obtain ⟨l7,r7,l8,r8⟩ := close phase
  have previous : T^[g+10] n≠T^[g+10] (n+2) := by
    rw [show g+10=7+(g+3) by omega,iterate_add_apply T 7 (g+3) n,
      iterate_add_apply T 7 (g+3) (n+2),low,high,l7,r7];omega
  constructor
  · rw [show g+11=8+(g+3) by omega,iterate_add_apply,low,l8]
  · rw [show g+11=8+(g+3) by omega,iterate_add_apply,high,r8]
  · intro i hi e
    have next := congrArg (T^[g+10-i]) e
    rw [←iterate_add_apply,←iterate_add_apply,Nat.sub_add_cancel (by omega : i≤g+10)] at next
    exact previous next

/-- Under the explicit affine size bound this is also the unique independent
meeting at or below the summed clock of the exhibited one. -/
theorem sum_optimal {g w n i j : ℕ} (wp : 0<w) (form : n+3=2^(g+3)*w)
    (phase : (3^(g+1)*w)%256=147) (large : 4*3^(2*(g+11))<n) (budget : i+j≤2*(g+11)) :
    T^[i] n=T^[j] (n+2) ↔ i=g+11 ∧ j=g+11 := by
  have endpt:=first wp form phase
  constructor
  · intro met
    have cap := (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
      (show max i j≤2*(g+11) by omega))).trans_lt large
    have same := (OrdinaryAffineMeetingClocks.short_meeting (k:=1) (d:=2) (x:=n)
      (by decide) cap (by simpa only [one_mul] using met)).1
    subst j
    have eq : i=g+11 := by by_contra ne;exact endpt.earlier i (by omega) met
    exact ⟨eq,eq⟩
  · rintro ⟨rfl,rfl⟩;exact endpt.lower.trans endpt.upper.symm

/-- Smaller member of the literal gap pair in the row-12210 to row-262 return. -/
def physical (u : ℕ) := 662256308861+753145430616*u

private theorem scaled (u : ℕ) : physical u+3=8*(3^23*u+82782038608) := by
  unfold physical;omega

/-- For every grade, the exact closing phase occupies one dyadic class of
the original row parameter. -/
theorem physical_class (g : ℕ) : ∃ r<2^g*256, ∀ u,
    (∃ w, physical u+3=2^(g+3)*w ∧ (3^(g+1)*w)%256=147) ↔ u ≡ r [MOD 2^g*256] := by
  obtain ⟨v,_,key⟩ := linear_class (a:=3^(g+1)) (b:=0) (t:=147) (by decide : 0<256)
    ((show Nat.Coprime 256 3 by decide).pow_right _)
  have compare (w : ℕ) : (3^(g+1)*w)%256=147 ↔ w ≡ v [MOD 256] := by
    simpa only [Nat.zero_add,Nat.ModEq,show (147:ℕ)%256=147 by decide] using key w
  have cp : (2^g*256).Coprime (3^23) := by
    rw [show 2^g*256=2^(g+8) by rw [pow_add];rfl]
    exact (by decide : Nat.Coprime 2 3).pow _ _
  obtain ⟨r,cap,address⟩ := division_class (a:=3^23) (b:=82782038608) (s:=v)
    (by positivity : 0<2^g) (by decide : 0<256) cp
  refine ⟨r,cap,fun u => ?_⟩
  rw [←address u]
  apply exists_congr
  intro w
  rw [scaled,factor,compare]
  simp only [Nat.mul_right_inj (by decide : (8:ℕ)≠0)]

/-- The first nonnegative representative has a small cofactor at every grade. -/
theorem physical_seed (g : ℕ) : ∃ r<2^g*256, ∃ w<2^45, 0<w ∧
    physical r+3=2^(g+3)*w ∧ (3^(g+1)*w)%256=147 := by
  obtain ⟨r,small,key⟩ := physical_class g
  obtain ⟨w,form,phase⟩ := (key r).mpr (Nat.ModEq.refl _)
  have raw := form
  rw [scaled,factor] at raw
  have eq := Nat.eq_of_mul_eq_mul_left (by decide : 0<(8:ℕ)) raw
  have dp : 0<2^g := by positivity
  have pad := Nat.le_mul_of_pos_right 82782038608 dp
  have bound : 2^g*w<2^g*2^45 := calc
    _ = 3^23*r+82782038608 := eq.symm
    _ < 3^23*(2^g*256)+82782038608 := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left small (by decide : 0<3^23)) _
    _ ≤ 3^23*(2^g*256)+82782038608*2^g := Nat.add_le_add_left pad _
    _ ≤ 2^g*2^45 := by ring_nf;omega
  have wp : 0<w := by by_contra! z;rw [show w=0 by omega] at phase;norm_num at phase
  exact ⟨r,small,w,Nat.lt_of_mul_lt_mul_left bound,wp,form,phase⟩

#print axioms smaller_requires
#print axioms sum_optimal
#print axioms physical_class
#print axioms physical_seed
end CollatzConjecture.OriginalGapTwoMeetingDescent

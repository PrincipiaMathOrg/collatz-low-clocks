import Collatz.Community.Ledger.OriginalGate54Contacts
namespace CollatzConjecture.FifthShortPaths
open Function
def source (q : ℕ) := 298+3456*q
set_option maxRecDepth 44000
set_option maxHeartbeats 4000000

def A (q : ℕ) := 407764+4718592*q
def B (q : ℕ) := 229042+2654208*q
def C (q : ℕ) := 28594+331776*q
def q45 (t : ℕ) := 12730685455813+35184372088832*t
def q57 (t : ℕ) := 96076792050570580+144115188075855872*t

theorem hard_low (t : ℕ) : shortcutStep^[2] (source (q57 t))=shortcutStep^[14] (A (q57 t)) := by
  have a : (source (q57 t))=332041393326771924778+2^2*(124515522497539473408*t) := by
    rw [show (2:ℕ)^2=4 by decide +kernel]
    unfold source q57;omega
  have b : (A (q57 t))=453347182355485934631124+2^14*(41505174165846491136*t) := by
    rw [show (2:ℕ)^14=16384 by decide +kernel]
    unfold A q57;omega
  rw [a,b,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[2] 332041393326771924778=249031044995078943584 by decide +kernel,
    show shortcutSlope 2 332041393326771924778=3 by decide +kernel,
    show shortcutStep^[14] 453347182355485934631124=249031044995078943584 by decide +kernel,
    show shortcutSlope 14 453347182355485934631124=9 by decide +kernel] <;> ring

theorem hard_high (t : ℕ) : shortcutStep^[64] (9*source (q57 t)-1)=shortcutStep^[76] (9*A (q57 t)-1) := by
  have a : (9*source (q57 t)-1)=2988372539940947323001+2^64*(243*t) := by
    rw [show (2:ℕ)^64=18446744073709551616 by decide +kernel]
    unfold source q57;omega
  have b : (9*A (q57 t)-1)=4080124641199373411680115+2^76*(81*t) := by
    rw [show (2:ℕ)^76=75557863725914323419136 by decide +kernel]
    unfold A q57;omega
  rw [a,b,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[64] 2988372539940947323001=2701703435345984144 by decide +kernel,
    show shortcutSlope 64 2988372539940947323001=16677181699666569 by decide +kernel,
    show shortcutStep^[76] 4080124641199373411680115=2701703435345984144 by decide +kernel,
    show shortcutSlope 76 4080124641199373411680115=50031545098999707 by decide +kernel] <;> ring

theorem three_in (t : ℕ) : shortcutStep^[2] (source (q45 t))=shortcutStep^[14] (A (q45 t)) := by
  have a : (source (q45 t))=43997248935290026+2^2*(30399297484750848*t) := by
    rw [show (2:ℕ)^2=4 by decide +kernel]
    unfold source q45;omega
  have b : (A (q45 t))=60070910546315983060+2^14*(10133099161583616*t) := by
    rw [show (2:ℕ)^14=16384 by decide +kernel]
    unfold A q45;omega
  rw [a,b,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[2] 43997248935290026=32997936701467520 by decide +kernel,
    show shortcutSlope 2 43997248935290026=3 by decide +kernel,
    show shortcutStep^[14] 60070910546315983060=32997936701467520 by decide +kernel,
    show shortcutSlope 14 60070910546315983060=9 by decide +kernel] <;> ring

theorem three_ab (t : ℕ) : shortcutStep^[49] (9*A (q45 t)-1)=shortcutStep^[45] (9*B (q45 t)-1) := by
  have a : (9*A (q45 t)-1)=540638194916843847539+2^49*(2654208*t) := by
    rw [show (2:ℕ)^49=562949953421312 by decide +kernel]
    unfold A q45;omega
  have b : (9*B (q45 t)-1)=304108984640724661313+2^45*(23887872*t) := by
    rw [show (2:ℕ)^45=35184372088832 by decide +kernel]
    unfold B q45;omega
  rw [a,b,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[49] 540638194916843847539=90411941515290041 by decide +kernel,
    show shortcutSlope 49 540638194916843847539=94143178827 by decide +kernel,
    show shortcutStep^[45] 304108984640724661313=90411941515290041 by decide +kernel,
    show shortcutSlope 45 304108984640724661313=10460353203 by decide +kernel] <;> ring

theorem three_bc (t : ℕ) : shortcutStep^[60] (B (q45 t))=shortcutStep^[57] (C (q45 t)) := by
  have a : (B (q45 t))=33789887182302740146+2^60*(81*t) := by
    rw [show (2:ℕ)^60=1152921504606846976 by decide +kernel]
    unfold B q45;omega
  have b : (C (q45 t))=4223735897787842482+2^57*(81*t) := by
    rw [show (2:ℕ)^57=144115188075855872 by decide +kernel]
    unfold C q45;omega
  rw [a,b,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[60] 33789887182302740146=223491432578690 by decide +kernel,
    show shortcutSlope 60 33789887182302740146=7625597484987 by decide +kernel,
    show shortcutStep^[57] 4223735897787842482=223491432578690 by decide +kernel,
    show shortcutSlope 57 4223735897787842482=7625597484987 by decide +kernel] <;> ring

theorem three_out (t : ℕ) : shortcutStep^[35] (9*C (q45 t)-1)=shortcutStep^[30] (9*source (q45 t)-1) := by
  have a : (9*C (q45 t)-1)=38013623080090582337+2^35*(3057647616*t) := by
    rw [show (2:ℕ)^35=34359738368 by decide +kernel]
    unfold C q45;omega
  have b : (9*source (q45 t)-1)=395975240417610233+2^30*(1019215872*t) := by
    rw [show (2:ℕ)^30=1073741824 by decide +kernel]
    unfold source q45;omega
  rw [a,b,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[35] 38013623080090582337=47624397176778293 by decide +kernel,
    show shortcutSlope 35 38013623080090582337=43046721 by decide +kernel,
    show shortcutStep^[30] 395975240417610233=47624397176778293 by decide +kernel,
    show shortcutSlope 30 395975240417610233=129140163 by decide +kernel] <;> ring

private theorem agree {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    {x y i j : ℕ} (hit : shortcutStep^[i] x=shortcutStep^[j] y) : P x↔P y := by
  have a:=OriginalGate54Contacts.labels inv i x
  rw [hit] at a
  exact a.trans (OriginalGate54Contacts.labels inv j y).symm

theorem hard {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (t : ℕ) :
    (P (source (q57 t)) ↔ P (9*source (q57 t)-1)) ↔ (P (A (q57 t)) ↔ P (9*A (q57 t)-1)) :=
  iff_congr (agree inv (hard_low t)) (agree inv (hard_high t))

theorem three {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (t : ℕ)
    (pa : P (A (q45 t))↔P (9*A (q45 t)-1)) (pb : P (B (q45 t))↔P (9*B (q45 t)-1))
    (pc : P (C (q45 t))↔P (9*C (q45 t)-1)) : P (source (q45 t))↔P (9*source (q45 t)-1) :=
  (agree inv (three_in t)).trans (pa.trans ((agree inv (three_ab t)).trans
    (pb.symm.trans ((agree inv (three_bc t)).trans (pc.trans (agree inv (three_out t)))))))

private theorem chart {m a k : Nat} (bound : a < m)
    (forward : ∀ t, 3*(a+m*t)+4=m*(2+3*t))
    (reverse : ∀ q, (3*q+4)*k+a=q+m*(q+2)) (q : Nat) :
    (∃ t,q=a+m*t) ↔ m∣3*q+4 := by
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,forward t⟩
  · rintro ⟨j,eq⟩
    have mod : q%m=a := calc
      q%m = (q+m*(q+2))%m := (Nat.add_mul_mod_self_left q m (q+2)).symm
      _ = ((3*q+4)*k+a)%m := congrArg (fun n : Nat=>n%m) (reverse q).symm
      _ = a%m := by rw [eq,Nat.mul_assoc,Nat.add_comm];exact Nat.add_mul_mod_self_left a m (j*k)
      _ = a := Nat.mod_eq_of_lt bound
    refine ⟨q/m,?_⟩
    have hd:=Nat.mod_add_div q m
    rw [mod] at hd
    exact hd.symm

theorem hard_phase (q : Nat) : (∃ t,q=q57 t) ↔ 144115188075855872∣3*q+4 :=
  chart (k:=48038396025285291) (by decide) (by intro t;omega) (by intro n;omega) q
#print axioms hard
#print axioms three
#print axioms hard_phase
end CollatzConjecture.FifthShortPaths
